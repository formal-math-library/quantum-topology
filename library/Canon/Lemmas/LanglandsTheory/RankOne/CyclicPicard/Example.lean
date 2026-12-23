import Canon.Lemmas.LanglandsTheory.RankOne.CyclicPicard.PointSheaves
import Canon.Lemmas.LanglandsTheory.RankOne.CyclicPicard.Ring

/-!
# A point with a generating line bundle that is not trivial

Over the ring of two planes glued along a hyperbola the line bundles on the point are the powers
of one of them and their inverses, no two alike.  So that one generates, its inverse is none of
its powers, and neither the structure sheaf nor its square generates.

## Main results

* `LanglandsTheory.RankOne.CyclicPicard.exists_generator_and_inverse`.
-/

open CategoryTheory Simplicial Opposite SSet MonoidalCategory InfinityCat InfinityCat.Operators
open DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsTheory.RankOne.CyclicPicard

universe u

variable (k : Type u) [CommRing k]

/-- The ground ring is discrete. -/
theorem deg_groundSemifree_eq_bot (n : ℤ) (hn : n ≠ 0) :
    (groundSemifree k).1.obj.deg n = ⊥ :=
  if_neg hn

/-- The ground ring is its own `H₀`. -/
def groundHomologyEquiv : k ≃+* (groundSemifree k).1.zeroHomology :=
  RingEquiv.ofBijective
    ((CommDGAlgCat.toZeroHomology (groundSemifree k).1).toRingHom.comp
      (groundCycle (deg_groundSemifree_eq_bot k)))
    ((bijective_toZeroHomology (deg_groundSemifree_eq_bot k)).comp
      ⟨fun _ _ h => congrArg Subtype.val h, fun a => ⟨a.1, rfl⟩⟩)

/-- A generator of the Picard group gives one of the Picard group of `H₀`. -/
theorem exists_generator_zeroHomology {g : CommRing.Pic k}
    (hg : (∀ c, ∃ n : ℤ, c = g ^ n) ∧ ∀ n : ℤ, g ^ n = 1 → n = 0) :
    ∃ g : CommRing.Pic (groundSemifree k).1.zeroHomology,
      (∀ c, ∃ n : ℤ, c = g ^ n) ∧ ∀ n : ℤ, g ^ n = 1 → n = 0 := by
  let e := groundHomologyEquiv k
  let F := CommRing.Pic.mapRingHom e.toRingHom
  let G := CommRing.Pic.mapRingHom e.symm.toRingHom
  have h₁ : ∀ c, F (G c) = c := fun c => by
    simpa [F, G, CommRing.Pic.mapRingHom_mapRingHom] using CommRing.Pic.mapRingHom_id_apply
  have h₂ : ∀ c, G (F c) = c := fun c => by
    simpa [F, G, CommRing.Pic.mapRingHom_mapRingHom] using CommRing.Pic.mapRingHom_id_apply
  refine ⟨F g, fun c => ?_, fun n hn => hg.2 n ?_⟩
  · obtain ⟨n, hn⟩ := hg.1 (G c)
    exact ⟨n, by rw [← map_zpow, ← hn, h₁]⟩
  · rw [← h₂ (g ^ n), map_zpow, hn, map_one]

variable [Algebra ℚ k]

/-- A line bundle on the point has a class. -/
theorem exists_hasClass_of_isLineBundle {x : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌}
    (hx : IsLineBundle (point k) x) : ∃ c, HasClass (value x) c := by
  obtain ⟨hc, y, hy, t, ht, ht₀⟩ := hx
  obtain ⟨P, ⟨i⟩, hP⟩ := exists_module x
  obtain ⟨Q, ⟨j⟩, hQ⟩ := exists_module y
  obtain ⟨φ⟩ := hasUnitTensor_iff.1 ⟨t, ht, ht₀⟩
  obtain ⟨c, h, -⟩ := exists_hasClass_of_iso_tensor (deg_groundSemifree_eq_bot k) (hP hc) (hQ hy)
    i j φ
  exact ⟨c, h⟩

/-- Every class is that of a connective sheaf. -/
theorem exists_connective_hasClass (c : CommRing.Pic (groundSemifree k).1.zeroHomology) :
    ∃ x : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌,
      IsConnectiveSheaf (point k) x ∧ HasClass (value x) c := by
  obtain ⟨Q, hQ, h⟩ := exists_hasClass (deg_groundSemifree_eq_bot k) c
  obtain ⟨x, ⟨i⟩⟩ := exists_sheaf Q
  exact ⟨x, isConnectiveSheaf_of_value i hQ, h.of_iso i⟩

/-- Sheaves with classes are inverse exactly when the classes are. -/
theorem hasUnitTensor_iff_mul_eq_one {x y : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌}
    {c d : CommRing.Pic (groundSemifree k).1.zeroHomology} (hx : HasClass (value x) c)
    (hy : HasClass (value y) d) :
    (∃ o, IsTensorOf (qcohProj (point k)) ![x.1, y.1] o ∧
      IsTensorOf (qcohProj (point k)) ![] o) ↔ c * d = 1 :=
  hasUnitTensor_iff.trans ((hx.tensor (deg_groundSemifree_eq_bot k) hy).nonempty_iso_iff
    (deg_groundSemifree_eq_bot k) (hasClass_unit (deg_groundSemifree_eq_bot k)))

/-- Every class is that of a line bundle. -/
theorem exists_lineBundle_hasClass (c : CommRing.Pic (groundSemifree k).1.zeroHomology) :
    ∃ x : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌,
      IsLineBundle (point k) x ∧ HasClass (value x) c := by
  obtain ⟨x, hx, hxc⟩ := exists_connective_hasClass k c
  obtain ⟨y, hy, hyc⟩ := exists_connective_hasClass k c⁻¹
  exact ⟨x, ⟨hx, y, hy, (hasUnitTensor_iff_mul_eq_one k hxc hyc).2 (mul_inv_cancel c)⟩, hxc⟩

/-- The structure sheaf has the trivial class. -/
theorem hasClass_structureSheaf : HasClass (value (structureSheaf (point k))) 1 :=
  (hasClass_unit (deg_groundSemifree_eq_bot k)).of_iso
    (nonempty_value_structureSheaf (k := k)).some

/-- Powers of sheaves have the powers of the classes. -/
theorem hasClass_of_isPowerOf {n : ℕ} {x t : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌}
    {c : CommRing.Pic (groundSemifree k).1.zeroHomology}
    (h : IsPowerOf (qcohProj (point k)) n x.1 t.1) (hx : HasClass (value x) c) :
    HasClass (value t) (c ^ n) :=
  (hx.linePower (deg_groundSemifree_eq_bot k) n).of_iso (nonempty_value_iso_linePower h).some

/-- A line bundle whose class generates the Picard group of `H₀` generates: every line bundle is a
power of it or inverse to one. -/
theorem isGeneratingLineBundle_of_hasClass {L : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌}
    {g : CommRing.Pic (groundSemifree k).1.zeroHomology} (hgen : ∀ c, ∃ n : ℤ, c = g ^ n)
    (hL : IsLineBundle (point k) L) (hLc : HasClass (value L) g) :
    IsLineBundle (point k) L ∧ ∀ N : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌,
      IsLineBundle (point k) N → ∃ (n : ℕ) (t : (QCoh (point k) : SSet.{u + 1}) _⦋0⦌),
        IsPowerOf (qcohProj (point k)) n L.1 t.1 ∧ (Nonempty (hoObj N ≅ hoObj t) ∨
          ∃ o, IsTensorOf (qcohProj (point k)) ![N.1, t.1] o ∧
            IsTensorOf (qcohProj (point k)) ![] o) := by
  refine ⟨hL, fun N hN => ?_⟩
  have hR := deg_groundSemifree_eq_bot k
  obtain ⟨c, hc⟩ := exists_hasClass_of_isLineBundle k hN
  obtain ⟨m, rfl⟩ := hgen c
  obtain ⟨t, ht⟩ := exists_isPowerOf L m.natAbs
  have htc := hasClass_of_isPowerOf k ht hLc
  refine ⟨m.natAbs, t, ht, ?_⟩
  rcases m.natAbs_eq with hm | hm
  · exact .inl (nonempty_hoObj_iso_iff.2 ((hc.nonempty_iso_iff hR htc).2
      (by conv_lhs => rw [hm, zpow_natCast])))
  · exact .inr ((hasUnitTensor_iff_mul_eq_one k hc htc).2
      (by conv_lhs => arg 1; rw [hm, zpow_neg, zpow_natCast]
          exact inv_mul_cancel _))

/-- On the point of the glued planes a generator and an inverse of it are not isomorphic. -/
theorem exists_generator_and_inverse :
    ∃ L M : (QCoh (point GluedPlanes) : SSet.{1}) _⦋0⦌,
      (IsLineBundle (point GluedPlanes) L ∧ ∀ N : (QCoh (point GluedPlanes) : SSet.{1}) _⦋0⦌,
        IsLineBundle (point GluedPlanes) N →
          ∃ (n : ℕ) (t : (QCoh (point GluedPlanes) : SSet.{1}) _⦋0⦌),
            IsPowerOf (qcohProj (point GluedPlanes)) n L.1 t.1 ∧ (Nonempty (hoObj N ≅ hoObj t) ∨
              ∃ o, IsTensorOf (qcohProj (point GluedPlanes)) ![N.1, t.1] o ∧
                IsTensorOf (qcohProj (point GluedPlanes)) ![] o)) ∧
        IsLineBundle (point GluedPlanes) M ∧
        (∃ o, IsTensorOf (qcohProj (point GluedPlanes)) ![M.1, L.1] o ∧
          IsTensorOf (qcohProj (point GluedPlanes)) ![] o) ∧ IsEmpty (hoObj M ≅ hoObj L) := by
  obtain ⟨g₀, hg₀⟩ := exists_generator_pic
  obtain ⟨g, hgen, hfree⟩ := exists_generator_zeroHomology GluedPlanes hg₀
  obtain ⟨L, hL, hLc⟩ := exists_lineBundle_hasClass GluedPlanes g
  obtain ⟨M, hM, hMc⟩ := exists_lineBundle_hasClass GluedPlanes g⁻¹
  refine ⟨L, M, isGeneratingLineBundle_of_hasClass GluedPlanes hgen hL hLc, hM,
    (hasUnitTensor_iff_mul_eq_one GluedPlanes hMc hLc).2 (inv_mul_cancel g), ⟨fun i => ?_⟩⟩
  have e := (hMc.nonempty_iso_iff (deg_groundSemifree_eq_bot GluedPlanes) hLc).1
    (nonempty_hoObj_iso_iff.1 ⟨i⟩)
  exact two_ne_zero (hfree 2 (by rw [zpow_two]; nth_rw 1 [← e]; exact inv_mul_cancel g))

end LanglandsTheory.RankOne.CyclicPicard

end
