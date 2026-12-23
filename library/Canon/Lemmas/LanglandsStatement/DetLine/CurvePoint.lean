import Canon.Lemmas.ClassicalLanglands.CurveBridge.CanonicalDuality
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Duality.CanonicalDuality
import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.DetPushforward.Twist
import Canon.Lemmas.Comodule.WeightInvariant
import Canon.Lemmas.LanglandsStatement.DetLine.GlobalSections
import Canon.Lemmas.LanglandsStatement.Whittaker.RhoTorsorExists
import Canon.Lemmas.FurtherNotions.NormalisedDeterminant
import Canon.Lemmas.StatementNotions.AmpleLineBundle.NonvanishingLocus

/-!
# Determinants of cohomology at multiples of a point of a curve

Let `i` be a family of points of a smooth projective curve.  The product of the determinants of
cohomology of `O(n i)` and `O(-n i)` is the power `n²` of the normal bundle of `i`, which is the
inverse image of the tangent bundle of the curve.  So for a representation `V` of a torus and its
dual, at the torus bundle `O(i)^l`, it is the power whose exponent is the sum of `l(w)²` over the
weights `w` of `V`.

## Main definitions

* `LanglandsStatement.detClass`: the class of the determinant of cohomology of a line bundle.
* `LanglandsStatement.torusDet`: the determinant at a torus bundle as an invariant of
  representations.

## Main results

* `LanglandsStatement.pullback_idealModule`: the conormal bundle of a family of points.
* `LanglandsStatement.torusDet_mul_dual`: the product for a representation and its dual.
* `LanglandsStatement.exists_torusBundle`: there are such torus bundles.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry
  ClassicalLanglands
open AlgebraicGeometry.DetCohomology
open Scheme (LineClass)

namespace LanglandsStatement

section Classes

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} {f : X ⟶ Spec (.of k)}
  [IsSmoothProjectiveCurve f] {S : Over (Spec (.of k))}

/-- The class of the determinant of cohomology of a line bundle on a family of curves. -/
def detClass : (Total f S).LineClass → S.left.LineClass :=
  Quotient.map (fun L ↦ ⟨detCohomology f S L.1,
    isInvertible_detCohomology_curve L.2.isVectorBundle⟩) fun _ _ ⟨e⟩ ↦ ⟨detCohomologyIso e⟩

/-- The determinant of cohomology of the structure sheaf is trivial. -/
theorem detClass_one : detClass (f := f) (S := S) 1 = 1 := by
  let B : Over (Spec (.of k)) := Over.mk (𝟙 _)
  let φ : S ⟶ B := Over.homMk S.hom
  have hO := (Scheme.Modules.isInvertible_unit (Total f B)).isVectorBundle
  let e := Scheme.Modules.pullbackUnitIso (totalMap f φ)
  have : IsIso e.hom := e.isIso_hom
  obtain ⟨β, -⟩ := exists_isDetBaseChangeTo φ hO e.hom
  have : Subsingleton B.left := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have h := LineClass.eq_one_of_subsingleton
    (LineClass.mk (detCohomology f B _) (isInvertible_detCohomology_curve hO))
  exact (LineClass.mk_eq_mk_iff.2 ⟨β.symm⟩).trans
    ((congrArg (LineClass.pullback φ.left) h).trans (map_one _))

variable {i : S.left ⟶ Total f S} (hi : i ≫ pullback.snd f S.hom = 𝟙 _)

/-- A twist down along a section changes the determinant by the inverse image along the section. -/
theorem detClass_mul (c : (Total f S).LineClass) :
    detClass (c * LineClass.mk _ (isInvertible_idealModule_section hi)) * LineClass.pullback i c =
      detClass c := by
  obtain ⟨L, hL, rfl⟩ := LineClass.mk_surjective c
  exact LineClass.mk_eq_mk_iff.2 (nonempty_detCohomology_twist_iso hi hL)

/-- The product of the determinants of cohomology of `O(-n i)` and `O(n i)`. -/
theorem detClass_zpow_mul (n : ℤ) :
    detClass (LineClass.mk _ (isInvertible_idealModule_section hi) ^ n) *
      detClass (LineClass.mk _ (isInvertible_idealModule_section hi) ^ (-n)) =
        LineClass.pullback i (LineClass.mk _ (isInvertible_idealModule_section hi)) ^ (-n ^ 2) := by
  set ι := LineClass.mk _ (isInvertible_idealModule_section hi)
  have key (n : ℕ) : detClass (ι ^ (n : ℤ)) * detClass (ι ^ (-n : ℤ)) =
      LineClass.pullback i ι ^ (-(n : ℤ) ^ 2) := by
    induction n with
    | zero => simp [detClass_one]
    | succ n ih =>
      have h₁ := eq_mul_inv_of_mul_eq (detClass_mul hi (ι ^ (n : ℤ)))
      have h₂ := detClass_mul hi (ι ^ (-(n + 1) : ℤ))
      rw [← zpow_add_one, map_zpow, ← zpow_neg] at h₁
      rw [← zpow_add_one, map_zpow, neg_add, neg_add_cancel_right] at h₂
      rw [Nat.cast_add_one, h₁, neg_add, ← h₂, mul_mul_mul_comm, ih, ← zpow_add, ← zpow_add]
      congr 1
      ring
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg
  · exact key n
  · rw [neg_neg, mul_comm, key, neg_sq]

variable (f) in
omit [IsAlgClosed k] in
/-- The canonical bundle of a curve is a line bundle. -/
theorem isInvertible_canonicalBundle : (Scheme.canonicalBundle f).IsInvertible :=
  have := CurveBridge.isIntegral f
  StatementNotions.isInvertible_of_rank_one
    (CurveBridge.hasLineFrames_canonicalBundle f).isLocallyFreeOfRank

/-- **Adjunction.** The conormal bundle of a section is the inverse image of the canonical bundle of
the curve. -/
theorem pullback_idealModule [CharZero k] :
    LineClass.pullback i (LineClass.mk _ (isInvertible_idealModule_section hi)) =
      LineClass.pullback (i ≫ pullback.fst f S.hom)
        (LineClass.mk _ (isInvertible_canonicalBundle f)) := by
  obtain ⟨ν, -⟩ := exists_isNaturalDuality f
  let ω := LineClass.pullback (pullback.fst f S.hom)
    (LineClass.mk _ (isInvertible_canonicalBundle f))
  have hν (c : (Total f S).LineClass) : detClass c = detClass (c⁻¹ * ω) := by
    obtain ⟨L, hL, rfl⟩ := LineClass.mk_surjective c
    rw [LineClass.inv_mk hL]
    exact LineClass.mk_eq_mk_iff.2 ⟨ν S L hL.isVectorBundle⟩
  set ι := LineClass.mk _ (isInvertible_idealModule_section hi)
  have h₁ := detClass_mul hi 1
  have h₂ := detClass_mul hi (ι⁻¹ * ω)
  rw [map_one, mul_one, one_mul, detClass_one] at h₁
  have h₃ := hν 1
  rw [inv_one, one_mul, detClass_one] at h₃
  rw [mul_right_comm, inv_mul_cancel, one_mul, ← hν, h₁, ← h₃, one_mul, map_mul, map_inv,
    inv_mul_eq_one] at h₂
  exact h₂.trans (LineClass.pullback_pullback _ _ _)

end Classes

variable {k : Type u} [Field k] [IsAlgClosed k] {C : Over (Spec (.of k))}
  [IsSmoothProjectiveCurve C.hom]

/-- The normalised determinant of a representation is the determinant of cohomology of its bundle,
if that is a line bundle. -/
theorem mk_normalisedDet {H : Type u} [CommRing H] [HopfAlgebra k H] {V : FDComod.{u, u} k H}
    {S : Over (Spec (.of k))}
    {F : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (C ⊗ S)}
    (hM : (F.associatedBundle V).IsInvertible) {hD} :
    LineClass.mk ((Bun.normalisedDet V (Scheme.Modules.structureModule C.left)).obj ⟨S, F⟩) hD =
      detClass (f := C.hom) (S := S) (LineClass.mk (F.associatedBundle V) hM) := by
  have hO := Scheme.Modules.isInvertible_unit C.left
  obtain ⟨i⟩ := FurtherNotions.NormalisedDet.nonempty_iso_detCohomologyModule (C := C)
    hO.isVectorBundle V
  have i' := StackModule.isoApp i ⟨S, F⟩
  rw [(Bun.isPerfectTwist_curve (C := C) hO.isVectorBundle).detCohomologyModule_obj V ⟨S, F⟩] at i'
  let c : (Total C.hom S).LineClass := LineClass.mk (F.associatedBundle V) hM
  have h : c * LineClass.pullback (pullback.fst C.hom S.hom) (LineClass.mk _ hO) = c :=
    (congrArg (c * ·) (map_one _)).trans (mul_one c)
  exact (LineClass.mk_eq_mk_iff.2 ⟨i'⟩).trans (congrArg (detClass (f := C.hom) (S := S)) h)

section Torus

open HopfAlgebra

variable {Λ : Type u} [AddCommGroup Λ] {S : Over (Spec (.of k))}
  (F : SchemeTorsor ((Spec (CommRingCat.of (AddMonoidAlgebra k Λ))).asOver
    (Spec (CommRingCat.of k))) (C ⊗ S))

/-- The normalised determinant at a bundle of a torus as an invariant of representations. -/
def torusDet (V : FDComod.{u, u} k (AddMonoidAlgebra k Λ)) : S.left.LineClass :=
  LineClass.mk ((Bun.normalisedDet V (Scheme.Modules.structureModule C.left)).obj ⟨S, F⟩)
    ((Bun.isLineBundle_normalisedDet V
      (Scheme.Modules.isInvertible_unit C.left).isVectorBundle).isInvertible ⟨S, F⟩)

/-- It is multiplicative in short exact sequences. -/
theorem torusDet_eq_mul (T : ShortComplex (FDComod.{u, u} k (AddMonoidAlgebra k Λ)))
    (hT : T.ShortExact) : torusDet F T.X₂ = torusDet F T.X₁ * torusDet F T.X₃ := by
  obtain ⟨e⟩ := FurtherNotions.nonempty_normalisedDet_iso_tensor (C := C)
    (Scheme.Modules.isInvertible_unit C.left).isVectorBundle T hT
  exact LineClass.mk_eq_mk_iff.2 ⟨StackModule.isoApp e ⟨S, F⟩⟩

variable {F} {i : S.left ⟶ Total C.hom S} (hi : i ≫ pullback.snd C.hom S.hom = 𝟙 _) {l : Λ →+ ℤ}
  (hF : ∀ χ : Λ, ∃ hM, LineClass.mk (F.associatedBundle (FDComod.character k χ)) hM =
    LineClass.mk _ (isInvertible_idealModule_section hi) ^ (-l χ))

include hF

/-- The determinant of a representation with a basis of weight vectors and of its dual at the torus
bundle `O(i)^l`. -/
theorem torusDet_mul_dual {κ : Type*} [Fintype κ] {V : FDComod.{u, u} k (AddMonoidAlgebra k Λ)}
    (b : Module.Basis κ k V) {w : κ → Λ}
    (hb : ∀ j, V.coact (b j) = TensorProduct.tmul k (b j) (AddMonoidAlgebra.single (w j) 1)) :
    torusDet F V * torusDet F (FDComod.dual V) =
      LineClass.pullback i (LineClass.mk _ (isInvertible_idealModule_section hi)) ^
        (-∑ j, l (w j) ^ 2) := by
  have hχ (χ : Λ) : torusDet F (FDComod.character k χ) =
      detClass (LineClass.mk _ (isInvertible_idealModule_section hi) ^ (-l χ)) := by
    obtain ⟨hM, h⟩ := hF χ
    exact (mk_normalisedDet hM).trans (congrArg _ h)
  let e := Fintype.equivFin κ
  let w' j := w (e.symm j)
  let c : Module.Basis (Fin (Fintype.card κ)) k V := b.reindex e
  have hc (j) : V.coact (c j) =
      TensorProduct.tmul k (c j) (AddMonoidAlgebra.single (w' j) 1) :=
    (congrArg V.coact (b.reindex_apply e j)).trans ((hb _).trans
      (congrArg (TensorProduct.tmul k · _) (b.reindex_apply e j).symm))
  let d : Module.Basis (Fin (Fintype.card κ)) k (FDComod.dual V) := c.dualBasis
  have hd (j) : (FDComod.dual V).coact (d j) =
      TensorProduct.tmul k (d j) (AddMonoidAlgebra.single (-w' j) 1) :=
    (congrFun c.coe_dualBasis j).symm ▸ FDComod.coact_dualBasis_of_weightBasis (M := V) c hc j
  have key (j) : torusDet F (FDComod.character k (w' j)) *
      torusDet F (FDComod.character k (-w' j)) = LineClass.pullback i
        (LineClass.mk _ (isInvertible_idealModule_section hi)) ^ (-l (w' j) ^ 2) := by
    rw [hχ, hχ, map_neg, detClass_zpow_mul hi, neg_sq]
  have hs (a : S.left.LineClass) (f : Fin (Fintype.card κ) → ℤ) : ∏ j, a ^ f j = a ^ ∑ j, f j :=
    (map_prod (zpowersHom _ a) (fun j ↦ Multiplicative.ofAdd (f j)) Finset.univ).symm
  rw [FDComod.eq_prod_of_weightBasis (torusDet F) (torusDet_eq_mul F) c hc,
    FDComod.eq_prod_of_weightBasis (torusDet F) (torusDet_eq_mul F) d hd,
    ← Finset.prod_mul_distrib, Finset.prod_congr rfl fun j _ ↦ key j, hs, Finset.sum_neg_distrib]
  exact congrArg _ (congrArg _ (e.symm.sum_comp fun j ↦ l (w j) ^ 2))

end Torus

omit [IsAlgClosed k] in
/-- There is a torus bundle `c^l`, for a class `c` of line bundles and a cocharacter `l`. -/
theorem exists_torusBundle {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    {Y : Over (Spec (CommRingCat.of k))} (c : Y.left.LineClass) (l : Λ →+ ℤ) :
    ∃ F : SchemeTorsor ((Spec (CommRingCat.of (AddMonoidAlgebra k Λ))).asOver
      (Spec (CommRingCat.of k))) Y, ∀ χ : Λ, ∃ hM,
        LineClass.mk (F.associatedBundle (FDComod.character k χ)) hM = c ^ l χ := by
  obtain ⟨M, hM, rfl⟩ := LineClass.mk_surjective c
  obtain ⟨F, hF⟩ := SplitTorus.exists_pushoutTorsor (k := k) l
    (StatementNotions.isLocallyFreeOfRank_one hM)
  refine ⟨F, fun χ ↦ ?_⟩
  obtain ⟨e⟩ := hF χ
  generalize l χ = n at e
  obtain n | n := n
  · obtain ⟨h, e'⟩ := StatementNotions.exists_mk_tensorPower_eq hM n
    exact ⟨h.of_iso e.symm, (LineClass.mk_eq_mk_iff.2 ⟨e⟩).trans (e'.trans (zpow_natCast _ n).symm)⟩
  · obtain ⟨h, e'⟩ := StatementNotions.exists_mk_tensorPower_eq hM.dual (n + 1)
    refine ⟨h.of_iso e.symm, (LineClass.mk_eq_mk_iff.2 ⟨e⟩).trans (e'.trans ?_)⟩
    rw [zpow_negSucc, ← inv_pow, LineClass.inv_mk]

end LanglandsStatement

end
