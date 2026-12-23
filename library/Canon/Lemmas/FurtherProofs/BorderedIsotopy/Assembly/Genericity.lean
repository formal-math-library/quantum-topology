/-
The conditions on a generic structure for twisted curves, together.
-/
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Generic.EmbeddedGenericity
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Generic.StratumBound

/-!
# The conditions on a generic structure for twisted curves

For the structures of a dense `G_δ` set of those split over a neighbourhood of the puncture the
conditions of the count of twisted curves hold at once: simple curves that are not trivial have
weight at least zero, the spaces of tautological maps of index zero and one are manifolds of that
dimension, and at the maps of index zero the kernels of models centred at a curve vanish.  For the
static curves far down and far up all this holds with every index one higher, and the kernels move
by translation.

## Main results

* `BorderedFloer.Isotopy.TwistedDiagram.IsRegularStructure`: the conditions.
* `BorderedFloer.Isotopy.TwistedDiagram.exists_isGδ_dense_isRegularStructure_all`: they hold for
  generic structures, for the twisted curves and for both kinds of static ones.
-/

open scoped Manifold Topology ENNReal
open Set Filter Metric HeegaardFloer FloerAnalysis

noncomputable section

namespace BorderedFloer.Isotopy

open Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}

/-- In genus zero the symmetric product is a point. -/
private theorem subsingleton_symmetricProduct (h0 : H.genus = 0) :
    Subsingleton (SymmetricProductSpace H.Surface H.genus) := by
  have : IsEmpty (Fin H.genus) := h0 ▸ Fin.isEmpty'
  exact SymmetricProductSpace.mk_surjective.subsingleton

/-- A tautological map of non-zero index needs positive genus. -/
theorem genus_pos_of_mem_tautMaps {J : H.StructureFamily} {x y : H.Generator}
    {n : H.Surface → ℤ} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
    (hindex : H.embeddedIndex x y n ρs ≠ 0)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hw : w ∈ tautMaps H J x y n ρs) : 0 < H.genus := by
  refine Nat.pos_of_ne_zero fun h0 => ?_
  obtain ⟨z, z', hne⟩ := exists_ne_of_mem_tautMaps hindex hw
  have := subsingleton_symmetricProduct h0
  exact hne (Subsingleton.elim _ _)

namespace TwistedDiagram

variable {V : Set H.Surface}

variable (H) in
/-- **The conditions on a generic structure** for curves whose index is at least `c`: simple curves
that are not trivial have weight at least `c`, the spaces of tautological maps of index `c` and
`c + 1` have charts of that dimension, and at those of index `c` the kernels of the models centred
at a curve move by translation, by amounts in `R`. -/
structure IsRegularStructure (p : ℝ≥0∞) [Fact (1 ≤ p)] (K : H.structuresSplitOver V) (c : ℕ)
    (R : Set ℝ) : Prop where
  /-- Simple curves that are not trivial have weight at least `c`. -/
  le_levelWeight : ∀ W : H.Surface → ℂ, Strips.IsAngularField H.1 W →
    ∀ (a b : H.Generator) (σ : List (Finset (Fin (4 * k) × Fin (4 * k)))) (X : Type)
      [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] (Pm Pp E : Set X)
      (u : X → H.Surface) (v : X → ℂ)
      (w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus))
      (m : H.Surface → ℤ),
      IsSimpleCurve H (K.1 : H.StructureFamily) a b σ Pm Pp E u v →
      IsTautological H.1 Pm Pp u v w → H.IsDomain Pm Pp u v m → (∀ ρ ∈ σ, ρ.Nonempty) →
      (∃ q, u q ∉ a.1) → c ≤ levelWeight H.1 W a b m σ Pm Pp v
  /-- The spaces of tautological maps are manifolds. -/
  exists_chart : ∀ (x y : H.Generator) (n : H.Surface → ℤ)
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) (m : ℕ), m = c ∨ m = c + 1 →
    H.embeddedIndex x y n ρs = m → ∀ w : tautMaps H (K.1 : H.StructureFamily) x y n ρs,
      ∃ Θ : OpenPartialHomeomorph (tautMaps H (K.1 : H.StructureFamily) x y n ρs)
        (EuclideanSpace ℝ (Fin m)), w ∈ Θ.source
  /-- The kernels move by translation. -/
  movesByTranslation : 0 < H.genus → ∀ (x y : H.Generator) (n : H.Surface → ℤ)
    (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))), H.embeddedIndex x y n ρs = c →
    ∀ w ∈ tautMaps H (K.1 : H.StructureFamily) x y n ρs, MovesByTranslation
      (fun K' : H.structuresSplitOver V => tautMaps H (K'.1 : H.StructureFamily) x y n ρs) R p K w

variable {W : H.Surface → ℂ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Generic structures satisfy the conditions for one kind of curves. -/
theorem exists_isGδ_dense_isRegularStructure (hp : 2 < p) (hp' : p ≠ ⊤)
    (hV : V ∈ 𝓝 H.puncture) (hVc : closure V ⊆ H.endChart.source) (hW : IsAngularField H W)
    {c : ℕ} {R : Set ℝ} (hc : c = 0 ∧ R = {0} ∨
      c = 1 ∧ R = univ ∧ ∀ z a, ∀ r : ℝ, H.twist (z + r * Complex.I) a = H.twist z a) :
    ∃ G : Set (H.structuresSplitOver V), IsGδ G ∧ Dense G ∧
      ∀ K ∈ G, H.IsRegularStructure p K c R := by
  have := baireSpace_structuresSplitOver (H := H.1) (V := V)
  obtain ⟨G₁, hG₁, hd₁, hgen⟩ := exists_isGδ_dense_levelWeight hV hVc hW (c := c)
    (hc.imp (fun h => by simp [h.1]) fun h => ⟨by simp [h.1], h.2.2⟩)
  rcases Nat.eq_zero_or_pos H.genus with h0 | hg
  · refine ⟨G₁, hG₁, hd₁, fun K hK => ⟨fun W hW => by exact_mod_cast hgen K hK W hW,
      fun x y n ρs m hm hi w => ?_, fun hg => absurd h0 hg.ne'⟩⟩
    obtain rfl : m = 0 := by
      by_contra hm0
      exact absurd (genus_pos_of_mem_tautMaps (by simpa [hi] using hm0) w.2) h0.le.not_gt
    have := subsingleton_symmetricProduct h0
    have : Unique (tautMaps H (K.1 : H.StructureFamily) x y n ρs) :=
      { default := w
        uniq := fun a => Subtype.ext (ContinuousMap.ext fun _ => Subsingleton.elim _ _) }
    exact ⟨(Homeomorph.homeomorphOfUnique _ _).toOpenPartialHomeomorph, by simp⟩
  obtain ⟨G₂, hG₂, hd₂, hgood⟩ := exists_isGδ_dense_goodMaps hp hp' hV hVc hW hg
  refine ⟨G₁ ∩ G₂, hG₁.inter hG₂, hd₁.inter_of_Gδ hG₁ hG₂ hd₂, fun K hK =>
    ⟨fun W hW => by exact_mod_cast hgen K hK.1 W hW, fun x y n ρs m _ hi w =>
      (hgood K hK.2 x y n ρs m hi w.1 w.2 n hi w.2).1, fun _ x y n ρs hi w hw =>
      (hgood K hK.2 x y n ρs c hi w hw n hi hw).2 R hc⟩⟩

/-- **Generic structures.**  For a dense `G_δ` set of the structures split over `V` the conditions
hold for the twisted curves and, with every index one higher, for the static curves far down and
far up. -/
theorem exists_isGδ_dense_isRegularStructure_all (hp : 2 < p) (hp' : p ≠ ⊤)
    (hV : V ∈ 𝓝 H.puncture) (hVc : closure V ⊆ H.endChart.source) (hW : IsAngularField H W) :
    ∃ G : Set (H.structuresSplitOver V), IsGδ G ∧ Dense G ∧ ∀ K ∈ G,
      H.IsRegularStructure p K 0 {0} ∧ H.bot.IsRegularStructure p K 1 univ ∧
        H.top.IsRegularStructure p K 1 univ := by
  have := baireSpace_structuresSplitOver (H := H.1) (V := V)
  obtain ⟨G₀, hG₀, hd₀, h₀⟩ := exists_isGδ_dense_isRegularStructure hp hp' hV hVc hW
    (.inl ⟨rfl, rfl⟩)
  obtain ⟨G₁, hG₁, hd₁, h₁⟩ := exists_isGδ_dense_isRegularStructure (H := H.bot) hp hp'
    hV hVc ⟨hW.toIsAngularField, hW.ne_zero_support⟩
    (.inr ⟨rfl, rfl, fun z a r => by simp [Twist.bot, Twist.slice]⟩)
  obtain ⟨G₂, hG₂, hd₂, h₂⟩ := exists_isGδ_dense_isRegularStructure (H := H.top) hp hp'
    hV hVc ⟨hW.toIsAngularField, fun a ha => absurd ha (notMem_empty a)⟩
    (.inr ⟨rfl, rfl, fun z a r => rfl⟩)
  exact ⟨G₀ ∩ (G₁ ∩ G₂), hG₀.inter (hG₁.inter hG₂),
    hd₀.inter_of_Gδ hG₀ (hG₁.inter hG₂) (hd₁.inter_of_Gδ hG₁ hG₂ hd₂),
    fun K hK => ⟨h₀ K hK.1, h₁ K hK.2.1, h₂ K hK.2.2⟩⟩

end TwistedDiagram

end BorderedFloer.Isotopy
