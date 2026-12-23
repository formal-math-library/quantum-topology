/-
The classes of the straight curves on the torus.
-/
import Canon.Lemmas.Links3.Surface.TorusCurveClass
import Canon.Lemmas.Surface.CurveSchoenflies

/-!
# The classes of the straight curves on the torus

Every essential simple closed curve on the torus is isotopic to a straight curve
`z ↦ (z ^ p, z ^ q)` with coprime `p` and `q`.  Curves of two different classes meet, and curves
isotopic to the straight curves of the slopes `(p, q)` and `(r, s)` have at least `|p s - q r|`
common points.

* `FurtherTheorems.CurveGraphDiameter.slopeClass p q h`: the class of the curve of slope `(p, q)`.
-/

open Set Surface Topology

noncomputable section

namespace FurtherTheorems.CurveGraphDiameter

/-- The class of the curve `z ↦ (z ^ p, z ^ q)` on the torus, for coprime `p` and `q`. -/
def slopeClass (p q : ℤ) (h : IsCoprime p q) : EssentialCurveClass (Circle × Circle) :=
  .mk _ (Published3.isEssentialCurve_torus h)

/-- The straight curve is a member of its class. -/
theorem range_mem_slopeClass {p q : ℤ} (h : IsCoprime p q) :
    (range fun z : Circle => (z ^ p, z ^ q)) ∈ slopeClass p q h :=
  ⟨Published3.isEssentialCurve_torus h, rfl⟩

/-- A curve that is ambient isotopic to a member of a class is a member of it. -/
theorem mem_of_ambientIsotopic {a : EssentialCurveClass (Circle × Circle)}
    {C D : Set (Circle × Circle)} (hC : C ∈ a) (h : Knot.AmbientIsotopic C D) : D ∈ a := by
  obtain ⟨hC, rfl⟩ := hC
  obtain ⟨G, -, -, rfl⟩ := id h
  exact ⟨hC.image (G 1), (Subtype.ext (Quot.sound (.of_ambientIsotopic h))).symm⟩

/-- Every essential curve on the torus has the class of a slope. -/
theorem exists_eq_slopeClass (a : EssentialCurveClass (Circle × Circle)) :
    ∃ (p q : ℤ) (h : IsCoprime p q), a = slopeClass p q h := by
  obtain ⟨C, hC, rfl⟩ := a.exists_mk
  obtain ⟨p, q, h, he⟩ := Published3.exists_torusClass hC
  exact ⟨p, q, h, Subtype.ext (Quot.sound (.of_ambientIsotopic
    (IsotopicWithCompactSupport.iff_ambientIsotopic.1 (CurveClass.mk_eq_mk_iff.1 he))))⟩

/-- Every member of the class of a slope is the end of an isotopy of the straight curve. -/
theorem exists_isotopy_of_mem_slopeClass {p q : ℤ} {h : IsCoprime p q} {C : Set (Circle × Circle)}
    (hC : C ∈ slopeClass p q h) : ∃ A : unitInterval × Circle → Circle × Circle, Continuous A ∧
      (∀ z, A (0, z) = (z ^ p, z ^ q)) ∧ (Function.Injective fun z => A (1, z)) ∧
      range (fun z => A (1, z)) = C := by
  obtain ⟨hC, he⟩ := hC
  obtain ⟨F, hF, hemb, h0, h1⟩ := (IsotopicB.equivalence.comap
    (Subtype.val : {C : Set (Circle × Circle) // IsMulticurve C} → _)).eqvGen_iff.1
      (Quot.eqvGen_exact (congrArg Subtype.val he.symm))
  let σ : Circle → range fun z : Circle => (z ^ p, z ^ q) := rangeFactorization _
  have hσ : Continuous σ := (Torus.continuous_slopeMap p q).subtype_mk _
  refine ⟨fun x => F (x.1, σ x.2), hF.comp (by fun_prop), fun z => h0 _,
    (hemb 1).injective.comp fun z w hzw => (Torus.isEmbedding_slopeMap h).injective
      (congrArg Subtype.val hzw), ?_⟩
  refine Eq.trans ?_ h1
  exact rangeFactorization_surjective.range_comp fun x => F (1, x)

/-- Curves of the classes of the slopes `(p, q)` and `(r, s)` have at least `|p s - q r|` common
points. -/
theorem natAbs_le_encard_inter {p q r s : ℤ} {h : IsCoprime p q} {h' : IsCoprime r s}
    {C D : Set (Circle × Circle)} (hC : C ∈ slopeClass p q h) (hD : D ∈ slopeClass r s h') :
    ((p * s - q * r).natAbs : ℕ∞) ≤ (C ∩ D).encard := by
  obtain ⟨A, hA, hA0, hA1, rfl⟩ := exists_isotopy_of_mem_slopeClass hC
  obtain ⟨B, hB, hB0, hB1, rfl⟩ := exists_isotopy_of_mem_slopeClass hD
  exact Torus.natAbs_le_encard_of_homotopy hA hB hA0 hB0 h hA1 hB1

/-- The straight curves of the slopes `(p, q)` and `(r, s)` have `|p s - q r|` common points, unless
this number is zero. -/
theorem encard_range_inter {p q r s : ℤ} (h : IsCoprime p q) (h' : IsCoprime r s)
    (hd : p * s - q * r ≠ 0) :
    ((range fun z : Circle => (z ^ p, z ^ q)) ∩ range fun z : Circle => (z ^ r, z ^ s)).encard =
      (p * s - q * r).natAbs := by
  have hn := Torus.ncard_range_slopeMap_inter h h' hd
  rw [← (finite_of_ncard_ne_zero (hn ▸ Int.natAbs_ne_zero.2 hd)).cast_ncard_eq, hn]

/-- Curves of two different classes on the torus meet. -/
theorem one_le_encard_inter {a b : EssentialCurveClass (Circle × Circle)} (hab : a ≠ b)
    {C D : Set (Circle × Circle)} (hC : C ∈ a) (hD : D ∈ b) : 1 ≤ (C ∩ D).encard := by
  obtain ⟨hC, rfl⟩ := hC
  obtain ⟨hD, rfl⟩ := hD
  rw [one_le_encard_iff_nonempty, ← not_disjoint_iff_nonempty_inter]
  exact fun hd => hab (Subtype.ext (Quot.sound (.of_ambientIsotopic
    (ambientIsotopic_torus_of_disjoint hC.1 hC.2.1 hD.1 hD.2.1 hd))))

/-- The classes of two slopes agree exactly when the slopes agree up to sign. -/
theorem slopeClass_eq_iff {p q r s : ℤ} (h : IsCoprime p q) (h' : IsCoprime r s) :
    slopeClass p q h = slopeClass r s h' ↔ p * s - q * r = 0 := by
  constructor
  · -- the curves that meet the second straight curve once meet the first one at most once
    intro he
    obtain ⟨v, u, huv⟩ := id h'
    have key (n : ℤ) : (p * v + q * u + n * (p * s - q * r)).natAbs ≤ 1 := by
      have hdet : r * (v + n * s) - s * (-u + n * r) = 1 := by linarith
      have hc : IsCoprime (-u + n * r) (v + n * s) := ⟨-s, r, by linarith⟩
      have h1 := natAbs_le_encard_inter (he ▸ range_mem_slopeClass h' : _ ∈ slopeClass p q h)
        (range_mem_slopeClass hc)
      rw [encard_range_inter h' hc (by omega), hdet, Nat.cast_le] at h1
      rwa [show p * v + q * u + n * (p * s - q * r) = p * (v + n * s) - q * (-u + n * r) by ring]
    by_contra hd
    have h0 := key 0
    have h3 := key 3
    omega
  · intro hd
    obtain ⟨a, b, hab⟩ := id h
    have hr : r = (a * r + b * s) * p := by linear_combination -r * hab - b * hd
    have hs : s = (a * r + b * s) * q := by linear_combination -s * hab + a * hd
    have hg : IsUnit (a * r + b * s) := h'.isUnit_of_dvd' ⟨p, hr⟩ ⟨q, hs⟩
    rcases Int.isUnit_iff.1 hg with hg | hg
    · rw [hg, one_mul] at hr hs
      subst hr hs
      rfl
    · rw [hg, neg_one_mul] at hr hs
      subst hr hs
      exact Subtype.ext (congrArg (Quot.mk _) (Subtype.ext (Torus.range_slopeMap_neg p q).symm))

end FurtherTheorems.CurveGraphDiameter
