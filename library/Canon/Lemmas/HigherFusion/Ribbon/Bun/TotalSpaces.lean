import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Total

/-!
# Spaces that are total spaces of constructible bundles

The total space of a constructible bundle over the simplex is known from the maps of its unzips.
If these map properly onto a space, compatibly with the link maps, and if two points over the open
cubes have the same image only if they are equal, then this space is the total space.

## Main results

* `HigherFusion.WalledBundle.exists_homeomorph`
-/

open Set Topology

namespace HigherFusion.WalledBundle

variable {P : ParameterSpace} {n : ℕ} {Y : WalledBundle P n} {X : Type} [TopologicalSpace X]

/-- **The total space is known from the maps of the unzips.**  If the unzips map properly onto a
space, compatibly with the link maps `hl` and injectively over the open cubes `hi`, then this space
is homeomorphic to the total space, over the maps of the unzips. -/
theorem exists_homeomorph {t : ∀ j, (Y.unzip j).space → X} (ht : ∀ j, IsProperMap (t j))
    (hl : ∀ i j (x : Y.overFace i j), t i (Y.toUnzip i j x) = t j x)
    (hi : ∀ i j (x : (Y.unzip i).space) (y : (Y.unzip j).space) (hx : ∀ k, x.1.2.2 k ∈ Ioc 0 1)
      (hy : ∀ k, y.1.2.2 k ∈ Ioc 0 1), t i x = t j y → totalPoint x hx = totalPoint y hy)
    (hs : ∀ x, ∃ j y, t j y = x) :
    ∃ φ : Y.TotalSpace ≃ₜ X, ∀ j (x : (Y.unzip j).space), φ (toTotal x) = t j x := by
  let f (z : Y.TotalSpace) : X := t z.1 ⟨z.2, z.2.2.1⟩
  have hf (j) (x : (Y.unzip j).space) : f (toTotal x) = t j x := by
    obtain ⟨i, h, hg⟩ := exists_toUnzip x
    exact (congrArg f (toTotal_eq h hg)).trans (hl i j ⟨x, h⟩)
  have hc : Continuous f := continuous_totalSpace_iff.2 fun j =>
    (ht j).continuous.congr fun x => (hf j x).symm
  have hinj : Function.Injective f := fun z w h =>
    hi z.1 w.1 ⟨z.2, z.2.2.1⟩ ⟨w.2, w.2.2.1⟩ z.2.2.2 w.2.2.2 h
  have hsurj : Function.Surjective f := fun x =>
    let ⟨j, y, h⟩ := hs x
    ⟨toTotal y, (hf j y).trans h⟩
  have hcl : IsClosedMap f := fun C hC => by
    have e : f '' C = ⋃ j, t j '' (toTotal ⁻¹' C) := by
      refine Set.ext fun x => ⟨?_, fun hx => ?_⟩
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨j, y, rfl⟩ := exists_toTotal_eq z
        exact mem_iUnion.2 ⟨j, y, hz, (hf j y).symm⟩
      · obtain ⟨j, y, hy, rfl⟩ := mem_iUnion.1 hx
        exact ⟨toTotal y, hy, hf j y⟩
    exact e ▸ isClosed_iUnion_of_finite fun j =>
      (ht j).isClosedMap _ (hC.preimage continuous_toTotal)
  exact ⟨(Equiv.ofBijective f ⟨hinj, hsurj⟩).toHomeomorphOfContinuousClosed hc hcl, hf⟩

end HigherFusion.WalledBundle
