/-
The foams of layers with a dot or a crossing on letters `E`.
-/
import Canon.Lemmas.FoamCategories.Foamation.MixedWeights

/-!
# The foams of dots and crossings between words

* `FoamCat.dotLayer`, `FoamCat.crossLayer`: the foam of a dot, resp. a crossing, on letters `E`
  between two words.
* `FoamCat.diagramFoam_gen_dot`, `FoamCat.diagramFoam_gen_cross`: they are the foams of the
  layers when the weights are bounded.
* `FoamCat.dotLayer_mem`, `FoamCat.crossLayer_mem`: they go between the ladders.
-/

universe u

open PresentedBicategory KacMoody

noncomputable section

namespace FoamCat

variable {m : ℕ} (n : ℕ) (k : Type u) [CommRing k]

/-- The foam of a dot on `E_i` between the words `u` and `v`. -/
def dotLayer (u : List (Letter (Fin (m - 1)))) (i : Fin (m - 1))
    (v : List (Letter (Fin (m - 1)))) (lam : Fin m → ℤ) : FoamCell k :=
  whisk k (rungWord n u (wordAct (act (glRoot m)) ((1, i) :: v) lam)) (rungWord n v lam)
    (generatorFoam k (Gen.dot i (wordAct (act (glRoot m)) v lam)))

/-- The foam of the crossing from `E_i E_j` to `E_j E_i` between the words `u` and `v`. -/
def crossLayer (u : List (Letter (Fin (m - 1)))) (i j : Fin (m - 1))
    (v : List (Letter (Fin (m - 1)))) (lam : Fin m → ℤ) : FoamCell k :=
  whisk k (rungWord n u (wordAct (act (glRoot m)) ((1, i) :: (1, j) :: v) lam)) (rungWord n v lam)
    (generatorFoam k (Gen.cross i j (wordAct (act (glRoot m)) v lam)))

variable {n k} {lam : Fin m → ℤ} {u v : List (Letter (Fin (m - 1)))} {i j : Fin (m - 1)}

open scoped Classical in
/-- The foam of a layer with a dot. -/
theorem diagramFoam_gen_dot :
    diagramFoam n k lam (gen k (glRoot m) lam u (Gen.dot i) v) =
      if WordBounded n ((1, i) :: v) lam then dotLayer n k u i v lam else 0 := by
  rw [gen, diagramFoam_ι]
  simp [dotLayer, Gen.dot, Gen.dom, Gen.cod]

open scoped Classical in
/-- The foam of a layer with a crossing. -/
theorem diagramFoam_gen_cross :
    diagramFoam n k lam (gen k (glRoot m) lam u (Gen.cross i j) v) =
      if WordBounded n ((1, i) :: (1, j) :: v) lam ∧ WordBounded n ((1, j) :: (1, i) :: v) lam then
        crossLayer n k u i j v lam
      else 0 := by
  rw [gen, diagramFoam_ι]
  simp [crossLayer, Gen.cross, Gen.dom, Gen.cod]

/-- The foam of a dot goes between its ladders. -/
theorem dotLayer_mem (h : WordBounded n ((1, i) :: v) lam) :
    dotLayer n k u i v lam ∈ foamCells k n (weightLabels n lam)
      (rungWord n (u ++ (1, i) :: v) lam) (rungWord n (u ++ (1, i) :: v) lam) := by
  have e := diagramFoam_ι_mem n k lam u v (Gen.dot i (wordAct (act (glRoot m)) v lam)) rfl
  rw [show (FreeAlgebra.ι k (u, Gen.dot i (wordAct (act (glRoot m)) v lam), v) : GlCell k m) =
    gen k (glRoot m) lam u (Gen.dot i) v from rfl, diagramFoam_gen_dot, if_pos h] at e
  simpa [Gen.dot, Gen.dom, Gen.cod] using e

/-- The foam of a crossing goes between its ladders. -/
theorem crossLayer_mem (hd : WordBounded n ((1, i) :: (1, j) :: v) lam)
    (hc : WordBounded n ((1, j) :: (1, i) :: v) lam) :
    crossLayer n k u i j v lam ∈ foamCells k n (weightLabels n lam)
      (rungWord n (u ++ (1, i) :: (1, j) :: v) lam)
      (rungWord n (u ++ (1, j) :: (1, i) :: v) lam) := by
  have e := diagramFoam_ι_mem n k lam u v (Gen.cross i j (wordAct (act (glRoot m)) v lam)) rfl
  rw [show (FreeAlgebra.ι k (u, Gen.cross i j (wordAct (act (glRoot m)) v lam), v) : GlCell k m) =
    gen k (glRoot m) lam u (Gen.cross i j) v from rfl, diagramFoam_gen_cross, if_pos ⟨hd, hc⟩] at e
  simpa [Gen.cross, Gen.dom, Gen.cod] using e

/-- The empty word has the empty ladder. -/
theorem rungWord_nil (lam : Fin m → ℤ) : rungWord n [] lam = [] := rfl

/-- The ladder of a word, the letter applied last split off. -/
theorem rungWord_cons (l : Letter (Fin (m - 1))) (w : List (Letter (Fin (m - 1))))
    (lam : Fin m → ℤ) :
    rungWord n (l :: w) lam =
      rungWord n [l] (wordAct (act (glRoot m)) w lam) ++ rungWord n w lam :=
  rungWord_append n [l] w lam

end FoamCat
