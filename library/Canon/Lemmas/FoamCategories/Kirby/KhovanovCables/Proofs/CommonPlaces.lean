/-
Plane points over which two drawn links have the same spots of towers.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.CarriedPlaces
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.DrawnReadings
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.OldSpots

/-!
# Common places of drawn links

Two complexes are compared with the labelled states of two drawn links that show the same parallels
in a tube.  If the spots of the complexes name the crossings and the points of these parallels, then
the links have common places at every crossing and on every arc: there a chain map that keeps the
spots keeps what lies over the plane.

## Main definitions

* `FoamCat.IsSpotAt`: the spot of a complex at a crossing or a marked point.
* `FoamCat.commonPlaces`: the plane points where two links have the same spots.
* `FoamCat.ConsistsOf`: drawn links that consist of parallels.
* `FoamCat.NamesParallels`: spots that name parallels.

## Main results

* `FoamCat.commonPlaces_subset`: chain maps keep the common places.
* `FoamCat.NamesParallels.exists_commonPlace`: every arc has common places.
-/

open Diagram Diagram.Layered Filter KhRTwo Set
open Canon (LinkDiagram)
open Canon.LinkHomology (Chains MarkedPoint pointDot_eq_of_samePlace)
open scoped Manifold Topology

noncomputable section

namespace FoamCat

section Common

variable {k : Type} [CommRing k] {K K' : TangleKom k 0} {Z W : Canon.DrawnDiagram} {ι : Type}

/-- Under the maps `φ` **the spot of the complex is the crossing or the marked point** of the
diagram. -/
def IsSpotAt {D : LinkDiagram} (φ : ∀ i, EmptyChains K i →ₗ[k] Chains k D) :
    Spot K → Fin D.numCrossings ⊕ MarkedPoint D.toUnorientedDiagram → Prop
  | .inl s, .inl c => IsCrossingAt φ s c
  | .inr A, .inr q => IsPointUnder φ A q
  | _, _ => False

/-- **The common places** of two drawn links under the maps `φ` and `φ'`: the crossings over such a
point of the plane, and the arcs, are there the same of the spots `σ` and `σ'`. -/
def commonPlaces (φ : ∀ i, EmptyChains K i →ₗ[k] Chains k Z.diagram)
    (φ' : ∀ i, EmptyChains K' i →ₗ[k] Chains k W.diagram) (σ : ι → Spot K) (σ' : ι → Spot K') :
    Set (ℝ × ℝ) :=
  {y | (∀ x x', Z.drawing.crossingPoint x = y → W.drawing.crossingPoint x' = y →
      ∃ c, IsSpotAt φ (σ c) (.inl x) ∧ IsSpotAt φ' (σ' c) (.inl x')) ∧
    ∀ q q', IsOver Z q y → IsOver W q' y →
      ∃ c, IsSpotAt φ (σ c) (.inr q) ∧ IsSpotAt φ' (σ' c) (.inr q')}

variable {φ : ∀ i, EmptyChains K i →ₗ[k] Chains k Z.diagram}
  {φ' : ∀ i, EmptyChains K' i →ₗ[k] Chains k W.diagram} {σ : ι → Spot K} {σ' : ι → Spot K'}

/-- The common places do not depend on the order of the links. -/
theorem commonPlaces_comm : commonPlaces φ φ' σ σ' = commonPlaces φ' φ σ' σ := by
  ext y
  constructor <;> exact fun h => ⟨fun x x' hx hx' => (h.1 x' x hx' hx).imp fun _ => And.symm,
    fun q q' hq hq' => (h.2 q' q hq' hq).imp fun _ => And.symm⟩

/-- **Chain maps that keep the spots keep the common places.** -/
theorem commonPlaces_subset {F : K.1 ⟶ K'.1} (hF : ∀ c, Keeps F (σ c) (σ' c)) :
    commonPlaces φ φ' σ σ' ⊆ carriedPlaces φ φ' F := by
  refine fun y h => ⟨fun x x' hx hx' => ?_, fun q q' hq hq' => ?_⟩
  · obtain ⟨c, hc, hc'⟩ := h.1 x x' hx hx'
    have hk := hF c
    revert hc hc' hk
    rcases σ c with s | A <;> rcases σ' c with s' | A' <;> intro hc hc' hk
    exacts [⟨s, s', hk, hc, hc'⟩, hc'.elim, hc.elim, hc.elim]
  · obtain ⟨c, hc, hc'⟩ := h.2 q q' hq hq'
    have hk := hF c
    revert hc hc' hk
    rcases σ c with s | A <;> rcases σ' c with s' | A' <;> intro hc hc' hk
    exacts [hc.elim, hc.elim, hc'.elim, ⟨A, A', hk, hc, hc'⟩]

end Common

variable {k : Type} [CommRing k] {K K' : TangleKom k 0} {Z W : Canon.DrawnDiagram}
  {r : ℕ} {T : FramedTangle r [] []} {D : PlaneDiagram r} {δ : ℝ} (S : StrandParameters T D δ)
  {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) r} (τ : Knot.Tube L) (P : ℕ × ℕ) (m : Fin r → ℕ)
  (y : Fin r → ℕ → ℝ)

/-- **The drawn link consists of the parallels** number `n < m i` at the places `y i n` of a tube:
every crossing is one of these parallels, and every free circle passes the parameter of a strand at
a level other than `P`. -/
structure ConsistsOf (Z : Canon.DrawnDiagram) : Prop where
  crossing : ∀ c, ∃ (j : ℕ) (i i' : Fin r) (up up' : Bool) (a b : ℕ) (θ θ' : ℝ),
    a < m i ∧ b < m i' ∧ IsTubeCrossing S τ Z j i i' up up' (y i a) (y i' b) θ θ' c
  circle : ∀ k, ∃ (i : Fin r) (n j s : ℕ) (up : Bool), n < m i ∧
    (levelWord [] T.layers j)[s]? = some (some i, up) ∧ (j, s) ≠ P ∧
      IsOver Z (.inr k) (planePoint (τ i (S.place (j, s), (y i n : ℂ))))

/-- The corner of a crossing at a slot. -/
def slotCorner : Fin 4 → Bool × Bool :=
  ![(false, false), (false, true), (true, true), (true, false)]

/-- **The spots of the complex name the parallels** at the places `y i n` of a tube: under the maps
`φ` they are the crossings of parallels with the corners there, and the points of the parallels at
the levels, but for `P`. -/
structure NamesParallels (φ : ∀ i, EmptyChains K i →ₗ[k] Chains k Z.diagram)
    (σ : OldSpot T (cableBase m) → Spot K) : Prop where
  crossing : ∀ {j : ℕ} {pw qw : List (TangleStrand r)} {i i' : Fin r} {up up' o : Bool}
    (hl : T.layers[j]? = some (pw, .inr (.inr (.inr ((some i, up), (some i', up'), o))), qw))
    (U : Fin (m i)) (V : Fin (m i')) {θ θ' : ℝ} {c : Fin Z.diagram.numCrossings},
    IsTubeCrossing S τ Z j i i' up up' (y i (laneIndex (m i) up U)) (y i' (laneIndex (m i') up' V))
      θ θ' c → IsSpotAt φ (σ (.crossing j pw qw _ _ o hl U V none)) (.inl c) ∧
        ∃ s, SlotsOver Z c s
            (fun t => planePoint (τ i (θ + upSign up * t, (y i (laneIndex (m i) up U) : ℂ))))
            (fun t => planePoint
              (τ i' (θ' + upSign up' * t, (y i' (laneIndex (m i') up' V) : ℂ)))) ∧
          ∀ e, IsSpotAt φ (σ (.crossing j pw qw _ _ o hl U V (some (slotCorner e))))
            (.inr (.inl (c, s + e)))
  point : ∀ {j s : ℕ} {i : Fin r} {up : Bool}
    (hx : (levelWord [] T.layers j)[s]? = some (some i, up)) (U : Fin (m i)), (j, s) ≠ P →
    ∀ q, IsOver Z q (planePoint (τ i (S.place (j, s), (y i (laneIndex (m i) up U) : ℂ)))) →
      IsSpotAt φ (σ (.point j s _ hx U)) (.inr q)

variable {S τ P m y} {φ : ∀ i, EmptyChains K i →ₗ[k] Chains k Z.diagram}
  {φ' : ∀ i, EmptyChains K' i →ₗ[k] Chains k W.diagram} {σ : OldSpot T (cableBase m) → Spot K}
  {σ' : OldSpot T (cableBase m) → Spot K'}

/-- A crossing of one drawn link is one of another where this has a crossing too. -/
theorem IsTubeCrossing.of_eq {j : ℕ} {i i' : Fin r} {up up' : Bool} {x x' θ θ' : ℝ}
    {c : Fin Z.diagram.numCrossings} (h : IsTubeCrossing S τ Z j i i' up up' x x' θ θ' c)
    {c' : Fin W.diagram.numCrossings}
    (hc : W.drawing.crossingPoint c' = Z.drawing.crossingPoint c) :
    IsTubeCrossing S τ W j i i' up up' x x' θ θ' c' where
  exists_layer := h.exists_layer
  abs_left := h.abs_left
  abs_right := h.abs_right
  meets := h.meets
  crossingPoint_eq := hc.trans h.crossingPoint_eq

/-- The spots at the marked points of one edge or free circle. -/
theorem IsSpotAt.of_samePlace {A : Spot K} {q q' : MarkedPoint Z.diagram.toUnorientedDiagram}
    (h : IsSpotAt φ A (.inr q)) (hq : Z.diagram.SamePlace q q') : IsSpotAt φ A (.inr q') := by
  rcases A with s | A
  · exact h
  · exact fun i v => (h i v).trans (by rw [pointDot_eq_of_samePlace hq])

/-- No arc passes over a crossing. -/
theorem not_isOver_crossingPoint {q : MarkedPoint Z.diagram.toUnorientedDiagram}
    (c : Fin Z.diagram.numCrossings) : ¬IsOver Z q (Z.drawing.crossingPoint c) := by
  rintro ⟨i, s, hs, hd, -⟩
  have h : Z.link.IsDoublePoint ((Z.drawing.strand (c, true)).1, (Z.drawing.strand (c, true)).2) :=
    (isDoublePoint_iff_strand _).2 ⟨(c, true), rfl, 0, by simp⟩
  obtain ⟨j, t, ht, hne⟩ := isDoublePoint_iff_exists_ne.1 h
  rw [KhRTwo.shadow_strand] at ht
  refine hd (isDoublePoint_iff_exists_ne.2 ?_)
  by_cases he : Z.link.curve j t = Z.link.curve i s
  · exact ⟨_, _, (KhRTwo.shadow_strand _ _).trans hs.symm, fun e => hne (he.trans e.symm)⟩
  · exact ⟨j, t, ht.trans hs.symm, he⟩

/-- The points of the four slots of a crossing. -/
theorem SlotsOver.eventually {c : Fin Z.diagram.numCrossings} {s : Fin 4} {α β : ℝ → ℝ × ℝ}
    (h : SlotsOver Z c s α β) (e : Fin 4) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), IsOver Z (.inl (c, s + e)) (![α (-t), β (-t), α t, β t] e) := by
  refine h.mono fun t ⟨h₀, h₁, h₂, h₃⟩ => ?_
  fin_cases e
  exacts [by simpa using h₀, h₁, h₂, h₃]

/-- **Two drawn links that show the same parallels** have common places at the crossings of the
first, and over any part of the plane around its crossings that contains the points at the levels
each of its arcs has common places. -/
theorem NamesParallels.exists_commonPlace (h : NamesParallels S τ P m y φ σ)
    (h' : NamesParallels S τ P m y φ' σ') (hZ : ConsistsOf S τ P m y Z)
    (hW : ∀ c, ∃ c', W.drawing.crossingPoint c' = Z.drawing.crossingPoint c) {B : Set (ℝ × ℝ)}
    (hB : ∀ c, B ∈ 𝓝 (Z.drawing.crossingPoint c))
    (hB' : ∀ (j s : ℕ) (i : Fin r) (up : Bool) (n : ℕ), n < m i →
      (levelWord [] T.layers j)[s]? = some (some i, up) → (j, s) ≠ P →
        planePoint (τ i (S.place (j, s), (y i n : ℂ))) ∈ B) :
    (∀ c, Z.drawing.crossingPoint c ∈ B ∩ commonPlaces φ φ' σ σ') ∧
      ∀ q, ∃ p ∈ B ∩ commonPlaces φ φ' σ σ', IsOver Z q p := by
  have cross : ∀ c, ∃ (j : ℕ) (pw qw : List (TangleStrand r)) (i i' : Fin r) (up up' o : Bool)
      (_ : T.layers[j]? = some (pw, .inr (.inr (.inr ((some i, up), (some i', up'), o))), qw))
      (U : Fin (m i)) (V : Fin (m i')) (θ θ' : ℝ),
      IsTubeCrossing S τ Z j i i' up up' (y i (laneIndex (m i) up U))
        (y i' (laneIndex (m i') up' V)) θ θ' c := fun c => by
    obtain ⟨j, i, i', up, up', a, b, θ, θ', ha, hb, h⟩ := hZ.crossing c
    obtain ⟨pw, qw, o, hl⟩ := h.exists_layer
    refine ⟨j, pw, qw, i, i', up, up', o, hl, ⟨_, laneIndex_lt up ha⟩, ⟨_, laneIndex_lt up' hb⟩, θ,
      θ', ?_⟩
    rwa [laneIndex_laneIndex up ha, laneIndex_laneIndex up' hb]
  have hτ : ∀ (i : Fin r) (x θ ε : ℝ),
      Continuous fun t : ℝ => planePoint (τ i (θ + ε * t, (x : ℂ))) := fun i x θ ε => by
    have h := (τ.contMDiff i).continuous
    fun_prop
  refine ⟨fun c => ⟨mem_of_mem_nhds (hB c), fun x x' hx hx' => ?_, fun q _ hq _ =>
    (not_isOver_crossingPoint c hq).elim⟩, ?_⟩
  · obtain ⟨j, pw, qw, i, i', up, up', o, hl, U, V, θ, θ', ht⟩ := cross x
    exact ⟨_, (h.crossing hl U V ht).1, (h'.crossing hl U V (ht.of_eq (hx'.trans hx.symm))).1⟩
  · rintro (⟨c, s₀⟩ | k)
    · obtain ⟨j, pw, qw, i, i', up, up', o, hl, U, V, θ, θ', ht⟩ := cross c
      obtain ⟨c', hc'⟩ := hW c
      obtain ⟨-, s, hs, hσ⟩ := h.crossing hl U V ht
      obtain ⟨-, s', hs', hσ'⟩ := h'.crossing hl U V (ht.of_eq hc')
      obtain ⟨e, rfl⟩ : ∃ e, s₀ = s + e := ⟨s₀ - s, (add_sub_cancel _ _).symm⟩
      set α := fun t => planePoint (τ i (θ + upSign up * t, (y i (laneIndex (m i) up U) : ℂ)))
      set β := fun t => planePoint (τ i' (θ' + upSign up' * t, (y i' (laneIndex (m i') up' V) : ℂ)))
      have hα : α 0 = Z.drawing.crossingPoint c := by simp [α, ht.crossingPoint_eq]
      have hβ : β 0 = Z.drawing.crossingPoint c := by simp [β, ht.crossingPoint_eq, ht.meets]
      have hlim : Tendsto (fun t => ![α (-t), β (-t), α t, β t] e) (𝓝[>] 0)
          (𝓝 (Z.drawing.crossingPoint c)) := by
        have h₁ : Continuous α := hτ i _ θ _
        have h₂ : Continuous β := hτ i' _ θ' _
        refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
        fin_cases e
        · exact ((h₁.comp continuous_neg).tendsto' 0 _ (by simp [hα]))
        · exact ((h₂.comp continuous_neg).tendsto' 0 _ (by simp [hβ]))
        · exact h₁.tendsto' 0 _ hα
        · exact h₂.tendsto' 0 _ hβ
      obtain ⟨t, h₁, h₂, h₃⟩ := ((hs.eventually e).and ((hs'.eventually e).and
        (hlim.eventually_mem (hB c)))).exists
      exact ⟨_, ⟨h₃, fun x _ hx _ => (not_isOver_crossingPoint x (hx ▸ h₁)).elim, fun q q' hq hq' =>
        ⟨_, (hσ e).of_samePlace (h₁.samePlace hq), (hσ' e).of_samePlace (h₂.samePlace hq')⟩⟩, h₁⟩
    · obtain ⟨i, n, j, s, up, hn, hs, hP, ho⟩ := hZ.circle k
      have hU := laneIndex_laneIndex up hn
      exact ⟨_, ⟨hB' j s i up n hn hs hP,
        fun x _ hx _ => (not_isOver_crossingPoint x (hx ▸ ho)).elim, fun q q' hq hq' =>
        ⟨.point j s _ hs ⟨_, laneIndex_lt up hn⟩,
          h.point hs ⟨_, laneIndex_lt up hn⟩ hP q (by rwa [hU]),
          h'.point hs ⟨_, laneIndex_lt up hn⟩ hP q' (by rwa [hU])⟩⟩, ho⟩

end FoamCat

end
