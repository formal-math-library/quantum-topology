/-
The maps of homology which surfaces in the line times a 3-manifold induce.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.HomologyMaps
import Canon.Lemmas.FurtherProofs.Orbifold.Surface.Basic

/-!
# Maps of surfaces

A surface between two links induces a map of their homology.  If it is cut along a link, then its
map is the product of those of the two parts.

## Main result

* `FurtherProofs.Orbifold.Bordism.IsSurface.isMap_comp`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function

noncomputable section

namespace FurtherProofs.Orbifold

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] {G : Ground Y}
  {D : ConeStructure (𝓘(ℝ, ℝ).prod (𝓡 3)) (ℝ × Y)} {N K P : FloerSlice}

/-- **Surfaces which are cut along a link** induce the product of the maps. -/
theorem Bordism.IsSurface.isMap_comp {X : Bordism (fun _ : Unit => N) fun _ : Unit => P}
    {L : Bordism (fun _ : Unit => N) fun _ : Unit => K}
    {R : Bordism (fun _ : Unit => K) fun _ : Unit => P}
    {e : OpenPartialHomeomorph (ℝ × N.Space) (ConeManifold D)}
    {e' : OpenPartialHomeomorph (ℝ × P.Space) (ConeManifold D)}
    {c : OpenPartialHomeomorph (ℝ × K.Space) (ConeManifold D)} {U V W : Set (ConeManifold D)}
    (hX : X.IsSurface G W (fun _ => e) fun _ => e') (hL : L.IsSurface G U (fun _ => e) fun _ => c)
    (hR : R.IsSurface G V (fun _ => c) fun _ => e') (hU : U.Nonempty) (hV : V.Nonempty)
    (hUW : U ⊆ W) (hVW : V ⊆ W) (hUV : Disjoint U V) (hW : W \ (U ∪ V) = range fun y => c (0, y))
    (hD : (univ ×ˢ closure G.region : Set (ℝ × Y)) ⊆ G.link.stillSet D)
    (he : G.IsNeck N.datum e) (he' : G.IsNeck P.datum e') (hc : G.IsNeck K.datum c)
    (hd : Disjoint (closure e.target) (closure e'.target))
    (hd₁ : Disjoint (closure e.target) (closure c.target))
    (hd₂ : Disjoint (closure c.target) (closure e'.target)) {f : N.homology →+ K.homology}
    {g : K.homology →+ P.homology} (hf : L.IsMap f) (hg : R.IsMap g) : X.IsMap (g.comp f) := by
  have h𝒮 : SliceType.indexStep FloerSlice ∣ 4 := dvd_rfl
  obtain ⟨T, F, hF, h1⟩ := Ground.exists_isTotal_isTiltedNeck hD (κ := Unit ⊕ Unit ⊕ Unit)
    (N := Sum.elim (fun _ => N.datum) (Sum.elim (fun _ => K.datum) fun _ => P.datum))
    (c := Sum.rec (fun _ => e) (Sum.rec (fun _ => c) fun _ => e'))
    (Sum.rec (fun _ => he) (Sum.rec (fun _ => hc) fun _ => he')) (by
      rintro (i | i | i) (k | k | k) hik
      exacts [absurd rfl hik, hd₁, hd, hd₁.symm, absurd rfl hik, hd₂, hd.symm, hd₂.symm,
        absurd rfl hik])
  have h2 := h1 (.inl ())
  have h3 := h1 (.inr (.inl ()))
  have h4 := h1 (.inr (.inr ()))
  obtain ⟨X₀, a, ha, _, _, hX₀⟩ := hX.exists_isEmbedded_of_isTotal h𝒮 (hU.mono hUW) hF
    (fun _ => h2) fun _ => h4
  obtain ⟨L₀, b, hb, _, _, hL₀⟩ := hL.exists_isEmbedded_of_isTotal h𝒮 hU hF (fun _ => h2)
    fun _ => h3
  obtain ⟨R₀, b', hb', _, _, hR₀⟩ := hR.exists_isEmbedded_of_isTotal h𝒮 hV hF (fun _ => h3)
    fun _ => h4
  exact hX₀.isMap_iff.2 (ha.isMap_comp hb hb' hUW hVW hUV hW h3.source_eq h3.agreesAlong
    (hL₀.isMap_iff.1 hf) (hR₀.isMap_iff.1 hg))

end FurtherProofs.Orbifold
