/-
The auxiliary choices for the torsion of a based complex of matrices, and its sign exponent.
-/
import Canon.Lemmas.Links2.Proofs.Torsion.BasedComplex
import Canon.Published2.BasedComplex.TorsionChoice

/-!
# The auxiliary choices for the torsion, and the sign exponent

Let `B` be a based complex given by matrices, and `C` a chain complex of vector spaces whose
differentials have these matrices in bases `c`.  The lifts and cycles `AdaptedLifts` from which the
torsion of `B` is computed are the official choices `Published2.BasedComplex.TorsionChoice` for `C`,
read in coordinates, and give the same alternating product of determinants.  The parity of the sign
exponent of `B` is the official one.

By `d_eq_sum` and `d_toBasis` this applies to every chain complex of finite length with bases and to
every based complex of matrices.

## Main results

* `adaptedLiftsEquiv`, `value_eq_torsionOf`: the choices and their values.
* `signExponent_eq`: the sign exponents.
-/

open CategoryTheory Module Canon

noncomputable section

namespace Published2.Links.Torsion

open BasedChainComplex.Coordinates Published2.BasedComplex

universe u v

variable {F : Type u} [Field F] {B : BasedChainComplex F} {C : ChainComplex (ModuleCat.{v} F) ℕ}
  {c : ∀ i, Module.Basis (Fin (B.rank i)) F (C.X i)}
  (hd : ∀ i j, (C.d (i + 1) i).hom (c (i + 1) j) = ∑ k, B.differential i k j • c i k)

section Choices

variable (hb : B.HomologyBasis)

/-- The official choices given by adapted lifts: the same chains and cycles, no longer in
coordinates. -/
def toTorsionChoice (A : B.AdaptedLifts hb) :
    TorsionChoice C fun i => (hb i).map (homologyEquiv hd i) where
  rank := B.prevRank
  lift i x := (c i).equivFun.symm (A.prevLift i x)
  cycle i j := cyclesEquiv hd i (A.cycle i j)
  isSplitting := by
    have hbd : ∀ i, _root_.Torsion.boundarySeq C
        (fun i x => (c i).equivFun.symm (A.prevLift i x)) (i + 1) i =
        ((c i).equivFun.symm : B.Chains i →ₗ[F] C.X i) ∘ fun x => B.d i (A.lift i x) :=
      fun i => funext fun x => d_equivFun_symm hd i _
    refine ⟨rfl, fun i => ?_, fun i => ?_, fun i j => ?_⟩
    · rw [hbd i]
      have hli : LinearIndependent F fun x => B.d i (A.lift i x) := by
        rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, A.span_lift i,
          Fintype.card_fin]
        rfl
      exact hli.map' _ (LinearEquiv.ker _)
    · have hle : LinearMap.range (C.d (i + 1) i).hom ≤
          (Submodule.span F (Set.range fun x => B.d i (A.lift i x))).map
            ((c i).equivFun.symm : B.Chains i →ₗ[F] C.X i) := by
        rw [A.span_lift i]
        rintro _ ⟨y, rfl⟩
        obtain ⟨y, rfl⟩ := (c (i + 1)).equivFun.symm.surjective y
        exact ⟨B.d i y, LinearMap.mem_range_self _ y, (d_equivFun_symm hd i y).symm⟩
      rw [Submodule.map_span, ← Set.range_comp] at hle
      rw [hbd i]
      exact hle
    · rw [Basis.map_apply, ← A.homologyMk_cycle i j, homologyEquiv_homologyMk]

variable {hb}

include hd in
/-- The boundaries of `B` in degree `i` are the coordinates of the image of the differential. -/
theorem map_boundaries (i : ℕ) :
    (B.boundaries i).map ((c i).equivFun.symm : B.Chains i →ₗ[F] C.X i) =
      LinearMap.range (C.d (i + 1) i).hom := by
  ext y
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨(c (i + 1)).equivFun.symm x, d_equivFun_symm hd i x⟩
  · rintro ⟨x, rfl⟩
    obtain ⟨x, rfl⟩ := (c (i + 1)).equivFun.symm.surjective x
    exact ⟨B.d i x, LinearMap.mem_range_self _ x, (d_equivFun_symm hd i x).symm⟩

/-- The boundaries of the chains chosen in degree `i + 1` span the image of the differential. -/
theorem span_boundarySeq (T : TorsionChoice C fun i => (hb i).map (homologyEquiv hd i)) (i : ℕ) :
    Submodule.span F (Set.range (_root_.Torsion.boundarySeq C T.lift (i + 1) i)) =
      LinearMap.range (C.d (i + 1) i).hom :=
  le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 fun x =>
    LinearMap.mem_range_self _ (T.lift (i + 1) x))) (T.isSplitting.2.2.1 i)

/-- No chain is chosen in degree `0`, and in degree `i + 1` as many as the dimension of the
boundaries in degree `i`. -/
theorem rank_eq_prevRank (T : TorsionChoice C fun i => (hb i).map (homologyEquiv hd i)) :
    T.rank = B.prevRank := by
  funext i
  cases i with
  | zero => exact T.isSplitting.1
  | succ i =>
    have h := finrank_span_eq_card (T.isSplitting.2.1 i)
    rw [span_boundarySeq hd T i, ← map_boundaries hd i, LinearEquiv.finrank_map_eq,
      Fintype.card_fin] at h
    exact h.symm

/-- The number of chains chosen in degree `i + 1` is the dimension of the boundaries in degree
`i`. -/
theorem rank_succ (T : TorsionChoice C fun i => (hb i).map (homologyEquiv hd i)) (i : ℕ) :
    T.rank (i + 1) = B.boundaryRank i :=
  congrFun (rank_eq_prevRank hd T) (i + 1)

/-- The adapted lifts given by official choices: the coordinates of the same chains and cycles. -/
def ofTorsionChoice (T : TorsionChoice C fun i => (hb i).map (homologyEquiv hd i)) :
    B.AdaptedLifts hb where
  cycle i j := (cyclesEquiv hd i).symm (T.cycle i j)
  homologyMk_cycle i j := by
    apply (homologyEquiv hd i).injective
    rw [homologyEquiv_homologyMk, LinearEquiv.apply_symm_apply, T.isSplitting.2.2.2 i j,
      Basis.map_apply]
  lift i j := (c (i + 1)).equivFun (T.lift (i + 1) (finCongr (rank_succ hd T i).symm j))
  span_lift i := by
    refine Submodule.map_injective_of_injective (c i).equivFun.symm.injective ?_
    rw [map_boundaries hd i, ← span_boundarySeq hd T i, Submodule.map_span, ← Set.range_comp,
      ← (finCongr (rank_succ hd T i).symm).surjective.range_comp]
    congr 2
    funext j
    refine (d_equivFun_symm hd i _).symm.trans ?_
    rw [LinearEquiv.symm_apply_apply]
    rfl

/-- Adapted lifts with the same cycles and chains are equal. -/
theorem adaptedLifts_ext {A A' : B.AdaptedLifts hb} (h : A.cycle = A'.cycle)
    (h' : A.lift = A'.lift) : A = A' := by
  cases A
  cases A'
  cases h
  cases h'
  rfl

/-- **The adapted lifts are the official choices** for the torsion: the same chains and cycles, read
in coordinates. -/
def adaptedLiftsEquiv :
    B.AdaptedLifts hb ≃ TorsionChoice C fun i => (hb i).map (homologyEquiv hd i) where
  toFun := toTorsionChoice hd hb
  invFun := ofTorsionChoice hd
  left_inv A := adaptedLifts_ext
    (funext fun i => funext fun j => (cyclesEquiv hd i).symm_apply_apply (A.cycle i j))
    (funext fun i => funext fun j => (c (i + 1)).equivFun.apply_symm_apply (A.lift i j))
  right_inv T := by
    have h := rank_eq_prevRank hd T
    obtain ⟨r, b, z, hs⟩ := T
    obtain rfl : r = B.prevRank := h
    unfold toTorsionChoice
    congr 1
    · funext i
      cases i with
      | zero => exact funext fun j => j.elim0
      | succ i => exact funext fun j => (c (i + 1)).equivFun.symm_apply_apply (b (i + 1) j)
    · exact funext fun i => funext fun j => (cyclesEquiv hd i).apply_symm_apply (z i j)

/-- Adapted lifts and the official choices that they are have the same alternating product of
determinants. -/
theorem value_eq_torsionOf (A : B.AdaptedLifts hb) :
    A.value = _root_.Torsion.torsionOf C c (adaptedLiftsEquiv hd A).lift
      (adaptedLiftsEquiv hd A).cycle B.length := by
  rw [A.value_eq_torsion, ← torsion_map hd,
    _root_.Torsion.torsion_eq_torsionOf (adaptedLiftsEquiv hd A).isSplitting c B.length
      B.rank_eq_zero]

end Choices

include hd in
/-- **The sign exponent** of a based complex has the parity of the official one. -/
theorem signExponent_eq : (B.signExponent : ZMod 2) = signExponent B.length C := by
  have h1 : ∀ i, finrank F (C.X i) = B.rank i := fun i => by
    rw [finrank_eq_card_basis (c i), Fintype.card_fin]
  have h2 : ∀ i, finrank F (C.homology i) = B.betti i := fun i =>
    (homologyEquiv hd i).finrank_eq.symm
  simp only [BasedChainComplex.signExponent, signExponent, h1, h2, Nat.cast_sum, Nat.cast_mul]

end Published2.Links.Torsion

end
