/-
Bundles over a cobordism of webs which are isomorphic without some points.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.SamePuncture
import Canon.Lemmas.FurtherProofs.Webs.ConicalPoints
import Canon.Lemmas.FurtherProofs.Webs.Fillings
import Canon.Lemmas.FurtherProofs.Webs.RegularBelow

/-!
# Bundles which are isomorphic without the tetrahedral points

A bundle over a cobordism of webs which is isomorphic to that of a marked connection without the
tetrahedral points is isomorphic to that of a marked connection with the same bundle after these
points are replaced by ends.

## Main result

* `InstantonWeb.CylinderCobordism.IsConical.exists_isFilling_of_isBundleMap`
-/

open scoped Manifold ContDiff Quaternion
open Set TopologicalSpace FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open FurtherProofs.Orbifold.OrbifoldSpace (regular lift)
open FurtherProofs.Orbifold.QuaternionBundle.Ends (Puncture)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace InstantonWeb.CylinderCobordism

attribute [local instance] borel

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] {S U w S' U' w' : Set M}
  {a : FloerData (𝓡 3) S U w} {b : FloerData (𝓡 3) S' U' w'} {S₄ U₄ w₄ : Set (ℝ × M)}
  {X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₄ U₄ w₄}
  {hX : ∀ i, Convex ℝ (X.atlas.domain i)} {ha : ∀ i, Convex ℝ (a.atlas.domain i)}
  {hb : ∀ i, Convex ℝ (b.atlas.domain i)} {α : MarkedConnection a.atlas U w}
  {β : MarkedConnection b.atlas U' w'} {c : MarkedConnection X.atlas U₄ w₄}
  {hα : X.left.IsAsymptotic c α (Iic (-1))} {hβ : X.right.IsAsymptotic c β (Ici 2)}
  {C : Set (Bifold X.atlas)}

local instance : BorelSpace M := ⟨rfl⟩

variable {T : SliceTerm (markedSlice a.metric a.isOriented ha α).quaternions}
  {T' : SliceTerm (markedSlice b.metric b.isOriented hb β).quaternions} {δ : ℝ}
  {m : (X.bifoldEnds ha hb hα hβ).Model X.isOriented hX (X.sliceTerm ha hb T T') δ} {κ ι : Type}
  [Finite ι] {N : κ → SliceDatum (𝓡 3)} {N₀ : ModTwoSlice} {ε : κ → ℝ} {O : Opens (Bifold X.atlas)}
  {T₀ : MetricFrame 𝓘(ℝ, Coord 4) O 4} {F₀ : QuaternionBundle T₀} {q : ι → Bifold X.atlas}
  {e : ι → OpenPartialHomeomorph (ℝ × N₀.datum.Slice) (Bifold X.atlas)} {r : ι → ℝ} {ν : ℕ}
  {K : Set (Bifold X.atlas)} {W : m.bundle.Ends N ε} {j : OpenPartialHomeomorph O (Bifold X.atlas)}
  {W₀ : F₀.Ends (Sum.elim N fun _ : ι => N₀.datum) (Sum.elim ε fun _ => 1)}

/-- **Bundles which are isomorphic to that of `m` without the points** are isomorphic to one with
the same puncture. -/
theorem IsConical.exists_isFilling_of_isBundleMap (h : X.IsConical hX N₀ q e r O C ν) (hδ : 0 ≤ δ)
    (hm : ∀ x, 0 < m.ends.time x → x ∈ C) (hW : ∀ x, 0 < W.time x → x ∈ C)
    (p : Puncture W₀ W j q K) (hCK : Disjoint C K)
    {T₁ : MetricFrame 𝓘(ℝ, Coord 4) (Bifold X.atlas) 4} {F₁ : QuaternionBundle T₁}
    (hF : F₁.IsRelative m.bundle C) {U : Bifold X.atlas → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {b : Bifold X.atlas → FormSpace}
    (hU : F₁.IsBundleMap m.bundle (.ofSet O O.isOpen) U (fun _ => 1) b) :
    ∃ (d : MarkedConnection X.atlas U₄ w₄) (hdα : X.left.IsAsymptotic d α (Iic (-1)))
      (hdβ : X.right.IsAsymptotic d β (Ici 2))
      (n : (X.bifoldEnds ha hb hdα hdβ).Model X.isOriented hX (X.sliceTerm ha hb T T') δ)
      (V : Bifold X.atlas → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (v : Bifold X.atlas → FormSpace),
      IsFilling q K W j W₀ n hm hW ∧ F₁.IsBundleMap n.bundle (.refl _) V (fun _ => 1) v ∧
        ∀ x ∉ K, lift x ∈ (regular : Set (Over X.atlas)) → V x = U x := by
  have h1 : ∀ i, F₁.IsConeAt N₀.datum (q i) (e i) (r i) := by
    obtain ⟨d, hdα, hdβ, n, h1⟩ := X.exists_model_eq ha hb hX hα hβ m hδ
      (fun _ => h.isMarkedRegion.mem_of_lt) h.isMarkedRegion.subset hm hF
    obtain ⟨rfl, h1⟩ := Sigma.mk.inj_iff.1 h1
    obtain ⟨rfl, -⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h1)
    exact h.isConeAt n.isConnection n.isIsometry n.isBundleMap
  obtain ⟨T₂, F₂, h2, h3, V, v, h4, hV, hVU⟩ := p.exists_isRelative_of_isBundleMap
    (fun _ => h.isLink.term_eq_zero) (fun _ => h.isLink.subsingleton) hF.isIdentification_frame h1
      h.mem_iff hU
  have h5 : F₂.IsRelative m.bundle C := h2.mono fun x hx hxK =>
    disjoint_left.1 hCK hx (interior_subset hxK)
  obtain ⟨d, hdα, hdβ, n, h6⟩ := X.exists_model_eq ha hb hX hα hβ m hδ
    (fun _ => h.isMarkedRegion.mem_of_lt) h.isMarkedRegion.subset hm h5
  obtain ⟨rfl, h6⟩ := Sigma.mk.inj_iff.1 h6
  obtain ⟨rfl, h6⟩ := Sigma.mk.inj_iff.1 (eq_of_heq h6)
  exact ⟨d, hdα, hdβ, n, V, v, ⟨h5, eq_of_heq h6, h4⟩, hV, hVU⟩

end InstantonWeb.CylinderCobordism
