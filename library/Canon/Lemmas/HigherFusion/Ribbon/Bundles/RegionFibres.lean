import Canon.Lemmas.HigherFusion.Ribbon.Bundles.FromRegions
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.IsoOperations
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Transport

/-!
# Constructible bundles whose fibres are regions of `ℝ³`

A constructible bundle over the simplex whose fibres over the vertices are regions of `ℝ³` is
isomorphic to a bundle that is described by open parts of the products of the cubes with these
regions, if its unzips are open parts of the products of the cubes with the fibres.

## Main results

* `HigherFusion.ConstructibleBundle.exists_simplexBundle_of_product`
-/

open CategoryTheory Set Filter Topology

noncomputable section

namespace HigherFusion.ConstructibleBundle

open ParameterSpace (cube)
open Region (face lower)

variable {P : ParameterSpace} {n : ℕ} (X : ConstructibleBundle P n) {D : Fin (n + 1) → Region P}
  (hD : ∀ j, (D j).IsBoundedManifold)

include hD

/-- A constructible bundle whose unzips are isomorphic to open parts of the products of the cubes
with regions is isomorphic to a bundle with these regions as fibres. -/
theorem exists_simplexBundle_of_iso {U : ∀ j : Fin (n + 1), Set (P.prod (cube j)).Space}
    (hU : ∀ j, Region.IsOpenPart (D j) (U j))
    (hU' : ∀ (j : Fin (n + 1)) (x : (P.prod (cube j)).Space), (x.1, x.2.1) ∈ (D j).space →
      (∀ k, x.2.2 k ∈ Ioc 0 1) → x ∈ U j)
    (Φ : ∀ j, (X.unzip j).Iso (Region.unzipFamily (D j) (U j)) (overCube P j)) :
    ∃ (b : Region.SimplexBundle P n) (hb : b.fibre = D),
      Nonempty (X ≅ b.toConstructible fun j => hb ▸ hD j) := by
  have hUD : ∀ j, ∀ x ∈ U j, (x.1, x.2.1) ∈ (D j).space ∧ ∀ k, x.2.2 k ∈ Icc 0 1 := fun j x hx =>
    ((hU j).eventually hx).self_of_nhds.1 hx
  have hV := fun j => (hD j).isManifold_unzip (hU j)
  have hO : ∀ i j : Fin (n + 1), ∃ O, IsOpen O ∧ U j ∩ {x | x.2.2 ∈ face i j} =
      O ∩ (Region.resolved (D j) {x | x.2.2 ∈ face i j}).space := fun i j => by
    obtain ⟨O, hO, hUO⟩ := hU j
    refine ⟨O, hO, Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
    · exact ⟨(hUO.le hx.1).1, (hUD j x hx.1).1, hx.2⟩
    · exact ⟨hUO.ge ⟨hx.1, hx.2.1, hx.2.2.1⟩, hx.2.2⟩
  let b : Region.SimplexBundle P n :=
    { fibre := D
      U := U
      link := X.transportLink Φ
      frame := X.transportFrame Φ
      subset := hUD
      generic := hU'
      isFramedMap := fun i j h => (Region.isFramedMap_unzip_iff (hD j) (hD i) (hU j) (hU i)
        ((Region.isClosed_face i j).preimage continuous_snd) (hO i j)).2
          (X.isFramedMap_transportLink Φ (hV j).subset h)
      refl := fun j x hx => X.transportLink_refl Φ hV ⟨(hUD j x hx).1, hx⟩
      trans := fun i j k h h' x hx => X.transportLink_trans Φ h h' ⟨(hUD k x hx).1, hx⟩ }
  exact ⟨b, rfl, ⟨X.transportIso Φ hV fun j => (hD j).isFibreBundle_unzip (hU' j)⟩⟩

/-- A constructible bundle whose unzips are open parts of the products of the cubes with the fibres
over the vertices, and whose fibres there are regions, is isomorphic to a bundle with these regions
as fibres. -/
theorem exists_simplexBundle_of_product
    (hX : ∀ j : Fin (n + 1), ∃ O : Set ((P.prod (cube j)).Points (X.unzip j).dim), IsOpen O ∧
      (∀ x, x.2 ∈ overStratum P j → x ∈ O) ∧
        Nonempty ((X.unzip j).Iso (((X.unzip j).pull fun b : (P.prod (cube j)).Point =>
          (b.1, 1)).inter (O ∩ {x | x.2 ∈ overCube P j})) (overCube P j)))
    (e : ∀ j, Nonempty (((X.unzip j).pull fun p => (p, 1)).Iso (D j).family univ)) :
    ∃ (b : Region.SimplexBundle P n) (hb : b.fibre = D),
      Nonempty (X ≅ b.toConstructible fun j => hb ▸ hD j) := by
  choose O hO hO' Ψ using hX
  let e (j) := (e j).some
  have hX := fun j => (X.isManifold j).subset
  have hD' := fun j => (hD j).isManifold.subset
  let e' (j : Fin (n + 1)) := (e j).pull (ParameterSpace.isSmooth_fst (Q := cube j))
    (fun _ h => hX j h) (hD' j)
  let U (j : Fin (n + 1)) : Set (P.prod (cube j)).Space :=
    {x | ((e' j).inv x, x.2) ∈ O j ∧ (x.1, x.2.1) ∈ (D j).space ∧ x.2 ∈ overCube P j}
  have hO'' : ∀ j, ∀ w ∈ O j ∩ {x | x.2 ∈ overCube P j}, ∀ᶠ z in 𝓝 w,
      z ∈ O j ∩ {x | x.2 ∈ overCube P j} ↔ z.2 ∈ overCube P j := fun j w hw => by
    filter_upwards [(hO j).mem_nhds hw.1] with z hz
    exact and_iff_right hz
  have Φ (j : Fin (n + 1)) := (Ψ j).some.trans (((e' j).inter (S' := U j)
    (fun w hw => (hO'' j w hw.2).filter_mono nhdsWithin_le_nhds)
      (fun w hw => and_congr_right fun _ => and_iff_right hw) (fun _ h => hX j h)
        fun _ h => hD' j h).mono (subset_univ _) (fun _ h => ⟨hX j h.1, h.2⟩)
          fun _ h => ⟨hD' j h.1, h.2⟩) (hX j) fun _ h => ⟨hD' j h.1, h.2⟩
  refine X.exists_simplexBundle_of_iso hD (U := U) (fun j => ?_)
    (fun j x hx hu => ⟨hO' j _ hu, hx, fun k => Ioc_subset_Icc_self (hu k)⟩) Φ
  obtain ⟨O', hO', h⟩ := continuousOn_iff'.1 ((e' j).isFramedMap_inv.continuousOn_map.prodMk
    continuous_snd.continuousOn) (O j) (hO j)
  exact ⟨O', hO', Set.ext fun x => ⟨fun hx => ⟨(h.le ⟨hx.1, hx.2.1, mem_univ _⟩).1, hx.2⟩,
    fun hx => ⟨(h.ge ⟨hx.1, hx.2.1, mem_univ _⟩).1, hx.2⟩⟩⟩

end HigherFusion.ConstructibleBundle

end
