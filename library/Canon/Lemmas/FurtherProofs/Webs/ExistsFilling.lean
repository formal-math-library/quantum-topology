/-
Marked bundles over a cobordism of foams with a given puncture exist.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.RelatedPunctures
import Canon.Lemmas.FurtherProofs.Webs.ConicalPoints
import Canon.Lemmas.FurtherProofs.Webs.Fillings
import Canon.Lemmas.FurtherProofs.Webs.RegularBelow
import Canon.Lemmas.FurtherProofs.Webs.SameBundles

/-!
# Marked bundles with a given puncture exist

Let a marked bundle over a cobordism of foams be isomorphic to another one without the tetrahedral
points.  Then it is isomorphic to one which is the same as the other one near the marked region and
without the points.

## Main result

* `InstantonWeb.CylinderCobordism.IsConical.exists_isFilling`
-/

open scoped Manifold ContDiff
open Set TopologicalSpace FurtherProofs.Orbifold FurtherProofs.Orbifold.Official
open FurtherProofs.Orbifold.QuaternionBundle.Ends (Puncture)

namespace InstantonWeb.CylinderCobordism

attribute [local instance] borel

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M] {S U w S' U' w' : Set M}
  {a : FloerData (𝓡 3) S U w} {b : FloerData (𝓡 3) S' U' w'} {S₄ U₄ w₄ : Set (ℝ × M)} {ι : Type}
  [Finite ι]
  {X : CylinderCobordism a.metric a.perturbation b.metric b.perturbation S₄ U₄ w₄}
  {hX : ∀ i, Convex ℝ (X.atlas.domain i)} {N₀ : ModTwoSlice} {q : ι → Bifold X.atlas}
  {e : ι → OpenPartialHomeomorph (ℝ × N₀.datum.Slice) (Bifold X.atlas)} {r : ι → ℝ}
  {O : Opens (Bifold X.atlas)} {C K : Set (Bifold X.atlas)} {ν : ℕ}
  {ha : ∀ i, Convex ℝ (a.atlas.domain i)} {hb : ∀ i, Convex ℝ (b.atlas.domain i)}
  {α : MarkedConnection a.atlas U w} {β : MarkedConnection b.atlas U' w'}
  {c c' : MarkedConnection X.atlas U₄ w₄} {hα : X.left.IsAsymptotic c α (Iic (-1))}
  {hβ : X.right.IsAsymptotic c β (Ici 2)} {hα' : X.left.IsAsymptotic c' α (Iic (-1))}
  {hβ' : X.right.IsAsymptotic c' β (Ici 2)}

local instance : BorelSpace M := ⟨rfl⟩

variable {T : SliceTerm (markedSlice a.metric a.isOriented ha α).quaternions}
  {T' : SliceTerm (markedSlice b.metric b.isOriented hb β).quaternions} {δ : ℝ}
  {m : (X.bifoldEnds ha hb hα hβ).Model X.isOriented hX (X.sliceTerm ha hb T T') δ}
  {m' : (X.bifoldEnds ha hb hα' hβ').Model X.isOriented hX (X.sliceTerm ha hb T T') δ}
  {j : OpenPartialHomeomorph O (Bifold X.atlas)} {T₀ : MetricFrame 𝓘(ℝ, Coord 4) O 4}
  {F₀ : QuaternionBundle T₀}
  {W₀ : F₀.Ends (Sum.elim (fun e => (X.slices ha hb α β e).datum (X.sliceTerm ha hb T T' e))
    fun _ : ι => N₀.datum) (Sum.elim (Sum.elim (fun _ => -1) fun _ => 1) fun _ => 1)}

/-- **A marked bundle which is isomorphic to that of `m` without the points** is isomorphic to one
with the same puncture. -/
theorem IsConical.exists_isFilling (h : X.IsConical hX N₀ q e r O C ν) (haf : Official.IsFree a)
    (hbf : Official.IsFree b) (hδ : 0 ≤ δ) (hm : ∀ x, 0 < m.ends.time x → x ∈ C)
    (p : Puncture W₀ m.ends j q K) (hCK : Disjoint C K)
    (hT : m'.frame.IsIdentification m.frame (.refl (Bifold X.atlas)))
    (hm' : m'.ends.AreIsomorphicOver m.ends (X.endGroup ha hb α β) O) :
    ∃ (d : MarkedConnection X.atlas U₄ w₄) (hdα : X.left.IsAsymptotic d α (Iic (-1)))
      (hdβ : X.right.IsAsymptotic d β (Ici 2))
      (n : (X.bifoldEnds ha hb hdα hdβ).Model X.isOriented hX (X.sliceTerm ha hb T T') δ),
      IsFilling q K m.ends j W₀ n hm hm ∧ c'.SameBundle d := by
  have : T2Space (Bifold X.atlas) := inferInstanceAs (T2Space (ℝ × M))
  obtain ⟨T₁, F₁, h₁, hW, hp, hi⟩ := hm'.exists_isRelative p (fun _ => h.isLink.term_eq_zero)
    (fun _ => h.isLink.subsingleton) hT
    (h.isConeAt m'.isConnection m'.isIsometry m'.isBundleMap) h.mem_iff
  have h₂ := h₁.mono fun x hx hxK => disjoint_left.1 hCK hx (interior_subset hxK)
  obtain ⟨d, hdα, hdβ, n, hn⟩ := X.exists_model_eq ha hb hX hα hβ m hδ
    (fun _ => h.isMarkedRegion.mem_of_lt) h.isMarkedRegion.subset hm h₂
  obtain ⟨rfl, hn⟩ := Sigma.mk.inj_iff.1 hn
  obtain ⟨rfl, hn⟩ := Sigma.mk.inj_iff.1 (eq_of_heq hn)
  have hn := eq_of_heq hn
  have hi' : m'.ends.AreIsomorphic n.ends (X.endGroup ha hb α β) := hn ▸ hi
  obtain ⟨_, _, h₃, -⟩ := id hi'
  exact ⟨d, hdα, hdβ, n, ⟨h₂, hn, hp⟩, (sameBundle_iff_areIsomorphic h.isMarkedRegion haf hbf m' n
    (h₃.isIdentification_frame fun _ _ => rfl)).2 hi'⟩

end InstantonWeb.CylinderCobordism
