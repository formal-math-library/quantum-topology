/-
The curves on the torus with coprime exponents do not separate.
-/
import Canon.Lemmas.Links2.NonseparatingCurve.Graph
import Canon.Lemmas.Links3.Surface.TorusCurveClass
import Canon.Lemmas.Torus.Automorphism

/-!
# Non-separating curves on the torus

The curve `z ↦ (z ^ p, z ^ q)` with coprime exponents does not separate the torus, and two such
curves whose exponents have determinant zero are isotopic.
-/

namespace Published2.NonseparatingCurve

open Set Surface

variable {p q r s : ℤ}

/-- The curve of a coprime pair does not separate the torus. -/
theorem isNonseparatingCurve_torus (h : IsCoprime p q) :
    IsNonseparatingCurve (range fun z : Circle => (z ^ p, z ^ q)) := by
  obtain ⟨a, b, hab⟩ := id h
  have h1 : p * a - -b * q = 1 := by linear_combination hab
  have h2 : (range fun z : Circle => (z ^ p, z ^ q)) =
      Torus.linMap p (-b) q a '' range fun z : Circle => (z, (1 : Circle)) := by
    simpa using (Torus.linMap_image_range_slopeMap p (-b) q a 1 0).symm
  have h3 := CircleGraph.isNonseparatingCurve (f := fun _ => 1) continuous_const
  let e := (Torus.linDiffeomorph h1).toHomeomorph
  rw [h2]
  refine ⟨h3.1.image e.isEmbedding, ?_⟩
  have h4 := h3.2.image e e.continuous.continuousOn
  rwa [e.image_compl] at h4

/-- Coprime pairs with determinant zero have the same class. -/
theorem torusClass_eq (h : IsCoprime p q) (h' : IsCoprime r s) (hd : p * s - q * r = 0) :
    Published3.torusClass h = Published3.torusClass h' := by
  obtain ⟨a, b, hab⟩ := id h
  have hr : r = (a * r + b * s) * p := by linear_combination -r * hab - b * hd
  have hs : s = (a * r + b * s) * q := by linear_combination -s * hab + a * hd
  have hu : IsUnit (a * r + b * s) := h'.isUnit_of_dvd' ⟨p, hr⟩ ⟨q, hs⟩
  generalize a * r + b * s = u at hr hs hu
  subst hr hs
  refine CurveClass.mk_eq_mk_iff.2 ?_
  rcases Int.isUnit_iff.1 hu with rfl | rfl
  · simpa using IsotopicWithCompactSupport.refl _
  · simpa only [neg_one_mul, Torus.range_slopeMap_neg] using IsotopicWithCompactSupport.refl _

end Published2.NonseparatingCurve
