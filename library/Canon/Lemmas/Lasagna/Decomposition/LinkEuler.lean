/-
A link is finitely many circles.
-/
import Canon.Lasagna.Filling
import Canon.AlgebraicTopology.EulerCharacteristic
import Canon.Lemmas.Manifold.CircleProdPair
import Canon.Lemmas.SingularHomology.EulerHandles
import Canon.Lemmas.SingularHomology.KnotComplement

/-!
# Links as finitely many circles

## Main results

* `Lasagna.OrientedFramedLink.exists_homeomorph_carrier`: a link is finitely many circles.
* `Lasagna.OrientedFramedLink.exists_isHomologyFinite_carrier`: so its Euler characteristic is zero.
-/

open scoped Manifold ContDiff
open Metric Set Function AlgebraicTopology

noncomputable section

namespace Lasagna

/-- A link in a Hausdorff manifold is homeomorphic to finitely many circles. -/
theorem OrientedFramedLink.exists_homeomorph_carrier {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    (K : OrientedFramedLink I M) : ∃ n, Nonempty (Circle × Fin n ≃ₜ K.carrier) := by
  obtain ⟨n, L, ν, -, -, -, -, ht, -⟩ := K.exists_parametrization'
  have hcar : K.carrier = ⋃ i, range (L i) := by
    ext p
    simp only [OrientedFramedLink.carrier, ht, mem_image, mem_ofPred_eq, mem_iUnion, mem_range]
    constructor
    · rintro ⟨v, ⟨i, t, a, -, rfl⟩, rfl⟩
      exact ⟨i, t, rfl⟩
    · rintro ⟨i, t, rfl⟩
      exact ⟨_, ⟨i, t, 1, one_pos, rfl⟩, rfl⟩
  choose γ hγi hγr using fun i => (L.periodic i).exists_circle_map (L.contMDiff i).continuous
    fun s t h => (L.injective h).2
  let f : Circle × Fin n → M := fun q => γ q.2 q.1
  have hf : Continuous f := continuous_prod_of_discrete_right.2 fun i => (γ i).continuous
  have hinj : Injective f := fun ⟨a, i⟩ ⟨b, k⟩ h => by
    obtain ⟨s, hs⟩ := (hγr i).subset (mem_range_self a)
    obtain ⟨t, ht⟩ := (hγr k).subset (mem_range_self b)
    obtain ⟨rfl, -⟩ := L.injective (hs.trans (h.trans ht.symm))
    exact Prod.ext (hγi i h) rfl
  have hr : range f = K.carrier := by
    rw [hcar]
    ext p
    simp only [mem_range, mem_iUnion, Prod.exists, f]
    rw [exists_comm]
    exact exists_congr fun i => Set.ext_iff.1 (hγr i) p
  exact ⟨n, ⟨(hf.isClosedEmbedding hinj).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hr)⟩⟩

/-- A link has the homology type of finitely many circles, so its Euler characteristic is zero. -/
theorem OrientedFramedLink.exists_isHomologyFinite_carrier {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    (K : OrientedFramedLink I M) :
    ∃ N, IsHomologyFinite K.carrier N ∧ eulerCharacteristic K.carrier = 0 := by
  obtain ⟨n, ⟨e⟩⟩ := K.exists_homeomorph_carrier
  have hfin : IsHomologyFinite (Fin n) (1 + n) :=
    (((isHomologyFinite_of_contractibleSpace (X := PUnit.{1})).fin_prod n).1).of_homeomorph
      (Homeomorph.prodPUnit (Fin n))
  obtain ⟨h1, h2⟩ := Manifold.eulerCharacteristic_circle_prod_eq_zero hfin
  exact ⟨_, h1.of_homeomorph e, (eulerCharacteristic_eq_of_homeomorph e).symm.trans h2⟩

end Lasagna

end
