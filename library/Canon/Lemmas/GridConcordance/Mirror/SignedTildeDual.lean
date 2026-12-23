/-
The signed tilde complex of a reflected grid diagram is the transpose.
-/
import Canon.Lemmas.Grid.HomologyGauge
import Canon.Lemmas.Grid.SignedCountOp
import Canon.Lemmas.Grid.HomologyModels
import Canon.Lemmas.GridConcordance.Mirror.RectReflect
import Canon.Lemmas.GridConcordance.Symmetry.Presentation
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Tilde grid homology with signs of a reflected diagram

Reflecting the torus in a vertical line pulls a sign assignment back to a sign assignment and
transposes the differential of the tilde complex.  Over a field a matrix and its transpose have
the same rank, so for a diagram of a knot the tilde homology of the reflected diagram has in
bidegree `(-d - (n - 1), -a - (n - 1))` the dimension of that of the diagram in `(d, a)`.

## Main results

* `GridConcordance.reflectSignAssignment`: the reflected sign assignment.
* `GridConcordance.finrank_map_supported_eq_rank`: the rank of a block of a matrix.
* `GridConcordance.finrank_gridHomology_add_rank_add_rank`: the dimension of a homology group in
  terms of the ranks of the differentials next to it.
* `GridConcordance.finrank_gridHomology_univ_reflectCols`: the duality.
-/

namespace GridConcordance

open Equiv Grid Finset

variable {m n : ℕ}

/-- The juxtaposition of two reflected rectangles, taken in the opposite order, is the reflection
of their juxtaposition. -/
theorem juxt_reflectRect (r₁ r₂ : EmptyRectB (m + 1)) (p : Fin (m + 1) × Fin (m + 1)) :
    juxt (reflectRect r₂) (reflectRect r₁) p = juxt r₁ r₂ (Fin.rev p.1, p.2) := by
  obtain ⟨i, j⟩ := p
  have h : ∀ r : EmptyRectB (m + 1),
      (reflectRect r).rect.chain (i, j) = r.rect.chain (Fin.rev i, j) := fun r => by
    conv_lhs => rw [← Fin.rev_rev i]
    exact reflectRect_chain r _ _
  simp only [juxt, Pi.add_apply, h]
  exact add_comm _ _

/-- The signs of a sign assignment, carried along the reflection in a vertical line. -/
def reflectSignAssignment (S : SignAssignment (m + 1)) : SignAssignment (m + 1) where
  sign r := S.sign (reflectRect r)
  sq r₁ r₂ r₁' r₂' h h' hs ht hj hnd := by
    have hj' : juxt (reflectRect r₂) (reflectRect r₁) =
        juxt (reflectRect r₂') (reflectRect r₁') :=
      funext fun p => by rw [juxt_reflectRect, juxt_reflectRect, hj]
    have hinj : Function.Injective (reflectRect (m := m)) := (reflectRectEquiv m).injective
    have hnd' : [reflectRect r₂, reflectRect r₁, reflectRect r₂', reflectRect r₁'].Nodup := by
      have : [r₂, r₁, r₂', r₁'].Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false] at hnd ⊢
        grind
      simpa using this.map hinj
    have key := S.sq (reflectRect r₂) (reflectRect r₁) (reflectRect r₂') (reflectRect r₁')
      (congrArg (reflectState m) h.symm) (congrArg (reflectState m) h'.symm)
      (congrArg (reflectState m) ht) (congrArg (reflectState m) hs) hj' hnd'
    rw [mul_comm, key, mul_comm]
  vert r₁ r₂ h := by
    rintro ⟨a, b, hab, hj⟩
    rw [mul_comm]
    refine S.vert (reflectRect r₂) (reflectRect r₁) (congrArg (reflectState m) h.symm)
      ⟨-b, -a, fun e => hab (neg_injective e).symm, funext fun p => ?_⟩
    rw [juxt_reflectRect, hj]
    simp only [vAnnulus, ← inArc_neg_rev a b (Fin.rev p.1), Fin.rev_rev]
  horiz r₁ r₂ h := by
    rintro ⟨c, d, hcd, hj⟩
    rw [mul_comm]
    refine S.horiz (reflectRect r₂) (reflectRect r₁) (congrArg (reflectState m) h.symm)
      ⟨c, d, hcd, funext fun p => ?_⟩
    rw [juxt_reflectRect, hj]
    rfl

/-- The reflected sign assignment at a rectangle. -/
theorem reflectSignAssignment_sign (S : SignAssignment (m + 1)) (r : EmptyRectB (m + 1)) :
    (reflectSignAssignment S).sign r = S.sign (reflectRect r) := rfl

section Rank

variable {ι κ k : Type*} [Field k]

/-- The image of the span of the basis vectors in `X`, when it lies in the span of those in `Y`,
has for dimension the rank of the block `X × Y` of the matrix of the map. -/
theorem finrank_map_supported_eq_rank (T : (ι →₀ k) →ₗ[k] (κ →₀ k)) (X : Set ι) (Y : Set κ)
    [Fintype X] [Fintype Y]
    (h : (Finsupp.supported k k X).map T ≤ Finsupp.supported k k Y) :
    Module.finrank k ((Finsupp.supported k k X).map T) =
      (Matrix.of fun (x : X) (y : Y) => T (Finsupp.single x.1 1) y.1).rank := by
  let L : (κ →₀ k) →ₗ[k] (Y → k) := LinearMap.pi fun y : Y => Finsupp.lapply y.1
  have hL : Function.Injective (L.domRestrict ((Finsupp.supported k k X).map T)) := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩ huv
    refine Subtype.ext (Finsupp.ext fun y => ?_)
    by_cases hy : y ∈ Y
    · exact congrFun huv ⟨y, hy⟩
    · rw [(Finsupp.mem_supported' _ _).1 (h hu) y hy, (Finsupp.mem_supported' _ _).1 (h hv) y hy]
  rw [← LinearMap.finrank_range_of_inj hL, Matrix.rank_eq_finrank_span_row]
  have himg : LinearMap.range (L.domRestrict ((Finsupp.supported k k X).map T)) =
      ((Finsupp.supported k k X).map T).map L := LinearMap.range_domRestrict _ _
  rw [himg, Finsupp.supported_eq_span_single, Submodule.map_span, Submodule.map_span,
    Set.image_image, Set.image_image, Set.image_eq_range]
  rfl

end Rank

section Homology

/-- For a differential `D` on a vector space and finite-dimensional pieces `A`, `B` with
`D B ≤ ker D ⊓ A`, the homology at `A` and the two ranks add up to the dimension of `A`. -/
theorem finrank_cyclesModBoundaries_add {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (D : V →ₗ[k] V) (A B : Submodule k V) [Module.Finite k A]
    (h : B.map D ≤ LinearMap.ker D ⊓ A) :
    Module.finrank k (cyclesModBoundaries D A B) + Module.finrank k (A.map D) +
        Module.finrank k (B.map D) = Module.finrank k A := by
  have h₁ := Submodule.finrank_quotient_add_finrank
    ((B.map D).comap (LinearMap.ker D ⊓ A).subtype)
  rw [(Submodule.comapSubtypeEquivOfLe h).finrank_eq] at h₁
  have h₂ := LinearMap.finrank_range_add_finrank_ker (D.domRestrict A)
  rw [LinearMap.range_domRestrict] at h₂
  have h₃ : Module.finrank k (LinearMap.ker (D.domRestrict A)) =
      Module.finrank k ↥(LinearMap.ker D ⊓ A) := by
    rw [← Submodule.finrank_map_subtype_eq, LinearMap.ker_domRestrict,
      Submodule.map_comap_subtype, inf_comm]
  have h₄ : Module.finrank k (cyclesModBoundaries D A B) = Module.finrank k
      (↥(LinearMap.ker D ⊓ A) ⧸ (B.map D).comap (LinearMap.ker D ⊓ A).subtype) := rfl
  omega

variable (G : Diagram n) (k : Type*) [Field k] {S : EmptyRectB n → ℤˣ}

/-- The dimension of a grid homology group and the ranks of the differentials out of and into its
bidegree add up to the dimension of the chains of the bidegree. -/
theorem finrank_gridHomology_add_rank_add_rank (hS : IsSignFunction k S) (Z : Finset (Fin n))
    (d : ℤ) (s : G.Component → ℚ) :
    Module.finrank k (G.gridHomology k S Z d s) +
        Module.finrank k ((G.gradedPiece k Z d s).map (G.blockedBoundary k S Z)) +
        Module.finrank k ((G.gradedPiece k Z (d + 1) s).map (G.blockedBoundary k S Z)) =
      Module.finrank k (G.gradedPiece k Z d s) := by
  rw [G.gridHomology_eq k S Z hS]
  let X := {g : Equiv.Perm (Fin n) × (Fin n → ℕ) |
    (∀ i ∈ Z, g.2 i = 0) ∧ G.generatorDegree g = (d, s)}
  have : Finite X := ((G.finite_setOf_generatorDegree_eq d s).subset fun g hg => hg.2).to_subtype
  have : Module.Finite k (G.gradedPiece k Z d s) :=
    Module.Finite.equiv (Finsupp.supportedEquivFinsupp X).symm
  refine finrank_cyclesModBoundaries_add _ _ _ ?_
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨LinearMap.congr_fun (G.blockedBoundary_comp_blockedBoundary_of_isSignFunction k hS Z) v,
    G.blockedBoundary_mem_gradedPiece k S Z hv⟩

end Homology

section Duality

variable (G : Diagram (m + 1)) (k : Type*) [Field k]

/-- The generators of the tilde complex of one bidegree. -/
abbrev tildeGenerators (G : Diagram n) (d : ℤ) (s : G.Component → ℚ) :
    Set (Perm (Fin n) × (Fin n → ℕ)) :=
  {g | (∀ i ∈ (Finset.univ : Finset (Fin n)), g.2 i = 0) ∧ G.generatorDegree g = (d, s)}

/-- The bidegree of a reflected grid state of a diagram of a knot. -/
theorem generatorDegree_reflectState_eq_iff (hG : ∀ i j, G.comp i = G.comp j)
    (x : Perm (Fin (m + 1))) (d : ℤ) (a : ℚ) :
    (reflectCols G).generatorDegree (reflectState m x, 0) = (-d - m, fun _ => -a - m) ↔
      G.generatorDegree (x, 0) = (d, fun _ => a) := by
  simp only [Diagram.generatorDegree_zero, Prod.mk.injEq]
  rw [maslov_reflectState G (reflectCols G) rfl x]
  refine and_congr ⟨fun h => by omega, fun h => by omega⟩ ?_
  have halex : ∀ i, (reflectCols G).alexander (reflectState m x) ((reflectCols G).comp i) =
      -G.alexander x (G.comp (Fin.rev i)) - m := fun i => by
    have h := G.alexander_mul_neg (reflectCols G) rfl rfl x i
    have hnum : G.numO (G.comp (Fin.rev i)) = m + 1 := by
      rw [Diagram.numO, show G.columns (G.comp (Fin.rev i)) = Finset.univ from
        Finset.eq_univ_iff_forall.2 fun j => G.mem_columns.2 (hG j _), Finset.card_univ,
        Fintype.card_fin]
    rw [hnum] at h
    exact h.trans (by push_cast; ring)
  constructor
  · intro h
    funext c
    obtain ⟨i, rfl⟩ := G.comp_surjective c
    have h1 := congrFun h ((reflectCols G).comp (Fin.rev i))
    rw [halex, Fin.rev_rev] at h1
    linarith
  · intro h
    funext c
    obtain ⟨i, rfl⟩ := (reflectCols G).comp_surjective c
    rw [halex, h]

/-- The generators of the tilde complex of a bidegree and of the dual bidegree of the reflected
diagram correspond under the reflection of grid states. -/
def tildeGeneratorsReflect (hG : ∀ i j, G.comp i = G.comp j) (d : ℤ) (a : ℚ) :
    tildeGenerators G d (fun _ => a) ≃
      tildeGenerators (reflectCols G) (-d - m) (fun _ => -a - m) where
  toFun g := ⟨(reflectState m g.1.1, 0), fun _ _ => rfl,
    (generatorDegree_reflectState_eq_iff G hG _ d a).2 (by
      have h0 : g.1.2 = 0 := funext fun i => g.2.1 i (Finset.mem_univ i)
      rw [← h0]; exact g.2.2)⟩
  invFun g := ⟨((reflectState m).symm g.1.1, 0), fun _ _ => rfl,
    (generatorDegree_reflectState_eq_iff G hG _ d a).1 (by
      have h0 : g.1.2 = 0 := funext fun i => g.2.1 i (Finset.mem_univ i)
      rw [Equiv.apply_symm_apply, ← h0]; exact g.2.2)⟩
  left_inv g := Subtype.ext (Prod.ext (Equiv.symm_apply_apply _ _)
    (funext fun i => (g.2.1 i (Finset.mem_univ i)).symm))
  right_inv g := Subtype.ext (Prod.ext (Equiv.apply_symm_apply _ _)
    (funext fun i => (g.2.1 i (Finset.mem_univ i)).symm))

/-- **The signed tilde differential of the reflected diagram is the transpose.** -/
theorem blockedBoundary_univ_reflect (S : EmptyRectB (m + 1) → ℤˣ) (x y : Perm (Fin (m + 1))) :
    (reflectCols G).blockedBoundary k (fun r => S (reflectRect r)) Finset.univ
        (Finsupp.single (reflectState m y, 0) 1) (reflectState m x, 0) =
      G.blockedBoundary k S Finset.univ (Finsupp.single (x, 0) 1) (y, 0) := by
  have key : ∀ (H : Diagram (m + 1)) (T : EmptyRectB (m + 1) → ℤˣ) (u v : Perm (Fin (m + 1))),
      H.blockedBoundary k T Finset.univ (Finsupp.single (u, 0) 1) (v, 0) =
        ∑ r ∈ Finset.univ.filter (fun r : EmptyRectB (m + 1) => r.src = u ∧ r.tgt = v ∧
          (∀ i, r.rect.chain (i, H.X i) = 0) ∧ ∀ i, r.rect.chain (i, H.O i) = 0),
          ((T r : ℤ) : k) := by
    intro H T u v
    rw [H.blockedBoundary_single, Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply, one_mul]
    rw [← Finset.sum_filter, Finset.filter_filter]
    refine Finset.sum_congr (Finset.filter_congr fun r _ => ?_) fun r _ => rfl
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      exact ⟨h1, congrArg Prod.fst h4, h2, fun i => h3 i (Finset.mem_univ i)⟩
    · rintro ⟨h1, h2, h3, h4⟩
      exact ⟨⟨h1, h3, fun i _ => h4 i⟩, Prod.ext h2 (funext fun i => by
        simp [H.rectExponent_eq_zero (h4 i)])⟩
  rw [key, key]
  refine Finset.sum_equiv (reflectRectEquiv m) (fun r => ?_) fun r _ => rfl
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change r.src = _ ∧ r.tgt = _ ∧ _ ↔
    reflectState m r.tgt = x ∧ reflectState m r.src = y ∧ _
  rw [← (reflectState m).symm_apply_eq, ← (reflectState m).symm_apply_eq]
  let ρ : Perm (Fin (m + 1)) := Fin.revPerm
  have hmark : ∀ σ : Perm (Fin (m + 1)), (∀ i, r.rect.chain (i, (σ * ρ) i) = 0) ↔
      ∀ i, (reflectRect r).rect.chain (i, σ i) = 0 := fun σ => by
    refine Fin.revPerm.forall_congr_left.trans (forall_congr' fun i => ?_)
    rw [Fin.revPerm_symm, Fin.revPerm_apply]
    conv_lhs => rw [← reflectRect_reflectRect r, reflectRect_chain_mark rfl]
  change _ ∧ _ ∧ (∀ i, r.rect.chain (i, (G.X * ρ) i) = 0) ∧
    (∀ i, r.rect.chain (i, (G.O * ρ) i) = 0) ↔ _
  rw [hmark, hmark]
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩⟩

/-- The rank of the differential out of a bidegree is that of the differential of the reflected
diagram into the dual bidegree. -/
theorem finrank_map_blockedBoundary_reflect (hG : ∀ i j, G.comp i = G.comp j)
    (S : EmptyRectB (m + 1) → ℤˣ) (d : ℤ) (a : ℚ) :
    Module.finrank k ((G.gradedPiece k Finset.univ (d + 1) fun _ => a).map
        (G.blockedBoundary k S Finset.univ)) =
      Module.finrank k (((reflectCols G).gradedPiece k Finset.univ (-d - m) fun _ => -a - m).map
        ((reflectCols G).blockedBoundary k (fun r => S (reflectRect r)) Finset.univ)) := by
  classical
  have hfin : ∀ (H : Diagram (m + 1)) d s, Finite (tildeGenerators H d s) := fun H d s =>
    ((H.finite_setOf_generatorDegree_eq d s).subset fun g hg => hg.2).to_subtype
  have : ∀ (H : Diagram (m + 1)) d s, Fintype (tildeGenerators H d s) := fun H d s =>
    have := hfin H d s
    Fintype.ofFinite _
  have hd : -d - (m : ℤ) = -(d + 1) - m + 1 := by omega
  have himg : ((reflectCols G).gradedPiece k Finset.univ (-d - m) fun _ => -a - m).map
      ((reflectCols G).blockedBoundary k (fun r => S (reflectRect r)) Finset.univ) ≤
        Finsupp.supported k k (tildeGenerators (reflectCols G) (-(d + 1) - m) fun _ => -a - m) :=
    Submodule.map_le_iff_le_comap.2 fun v hv => by
      rw [hd] at hv
      exact (reflectCols G).blockedBoundary_mem_gradedPiece k _ _ hv
  have himg' : (G.gradedPiece k Finset.univ (d + 1) fun _ => a).map
      (G.blockedBoundary k S Finset.univ) ≤
        Finsupp.supported k k (tildeGenerators G d fun _ => a) :=
    Submodule.map_le_iff_le_comap.2 fun v hv => G.blockedBoundary_mem_gradedPiece k _ _ hv
  refine (finrank_map_supported_eq_rank _ (tildeGenerators G (d + 1) fun _ => a)
    (tildeGenerators G d fun _ => a) himg').trans ?_
  refine Eq.trans ?_ (finrank_map_supported_eq_rank _
    (tildeGenerators (reflectCols G) (-d - m) fun _ => -a - m)
    (tildeGenerators (reflectCols G) (-(d + 1) - m) fun _ => -a - m) himg).symm
  rw [← Matrix.rank_transpose, ← Matrix.rank_reindex
    (tildeGeneratorsReflect G hG d a) (tildeGeneratorsReflect G hG (d + 1) a)]
  congr 1
  ext x' y'
  obtain ⟨x, rfl⟩ := (tildeGeneratorsReflect G hG d a).surjective x'
  obtain ⟨y, rfl⟩ := (tildeGeneratorsReflect G hG (d + 1) a).surjective y'
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.transpose_apply, Matrix.of_apply]
  have hx : x.1 = (x.1.1, 0) := Prod.ext rfl (funext fun i => x.2.1 i (Finset.mem_univ i))
  have hy : y.1 = (y.1.1, 0) := Prod.ext rfl (funext fun i => y.2.1 i (Finset.mem_univ i))
  rw [hx, hy]
  exact (blockedBoundary_univ_reflect G k S y.1.1 x.1.1).symm

/-- The chains of a bidegree and of the dual bidegree have the same dimension. -/
theorem finrank_gradedPiece_univ_reflect (hG : ∀ i j, G.comp i = G.comp j) (d : ℤ) (a : ℚ) :
    Module.finrank k ((reflectCols G).gradedPiece k Finset.univ (-d - m) fun _ => -a - m) =
      Module.finrank k (G.gradedPiece k Finset.univ d fun _ => a) :=
  ((Finsupp.supportedEquivFinsupp _).trans <|
    (Finsupp.domLCongr (tildeGeneratorsReflect G hG d a).symm).trans
      (Finsupp.supportedEquivFinsupp _).symm).finrank_eq

/-- **Mirror duality of tilde grid homology with signs.** For a diagram of a knot, over a field,
the tilde homology of the reflected diagram in bidegree `(-d - (n - 1), -a - (n - 1))` has the
dimension of that of the diagram in bidegree `(d, a)`, for any two sign assignments. -/
theorem finrank_gridHomology_univ_reflectCols (hG : ∀ i j, G.comp i = G.comp j)
    (S S' : SignAssignment (m + 1)) (d : ℤ) (a : ℚ) :
    Module.finrank k
        ((reflectCols G).gridHomology k S'.sign Finset.univ (-d - m) fun _ => -a - m) =
      Module.finrank k (G.gridHomology k S.sign Finset.univ d fun _ => a) := by
  obtain ⟨e⟩ := (reflectCols G).nonempty_gridHomology_linearEquiv_of_signAssignment (k := k) S'
    (reflectSignAssignment S) Finset.univ (-d - m) fun _ => -a - m
  rw [e.finrank_eq]
  have h1 := finrank_gridHomology_add_rank_add_rank G k (S.isSignFunction k) Finset.univ d
    fun _ => a
  have h2 := finrank_gridHomology_add_rank_add_rank (reflectCols G) k
    ((reflectSignAssignment S).isSignFunction k) Finset.univ (-d - m) fun _ => -a - m
  have hp := finrank_gradedPiece_univ_reflect G k hG d a
  have hr1 := finrank_map_blockedBoundary_reflect G k hG S.sign d a
  have hr2 := finrank_map_blockedBoundary_reflect G k hG S.sign (d - 1) a
  have hd1 : -(d - 1) - (m : ℤ) = -d - m + 1 := by ring
  rw [hd1, show d - 1 + 1 = d by ring] at hr2
  change _ + Module.finrank k (Submodule.map
    ((reflectCols G).blockedBoundary k (fun r => S.sign (reflectRect r)) Finset.univ) _) +
    Module.finrank k (Submodule.map
    ((reflectCols G).blockedBoundary k (fun r => S.sign (reflectRect r)) Finset.univ) _) = _ at h2
  omega

end Duality

end GridConcordance
