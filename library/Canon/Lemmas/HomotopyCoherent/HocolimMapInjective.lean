/-
Injective maps and collapses of homotopy colimits induced by strict maps of diagrams.
-/
import Canon.Lemmas.HomotopyCoherent.HocolimCofibred
import Canon.Lemmas.HomotopyCoherent.HocolimMap
import Canon.Lemmas.HomotopyCoherent.HocolimSeparation
import Canon.Lemmas.Topology.Collapse

/-!
# Embeddings and collapses of homotopy colimits

Let `φ` be a strict map between two homotopy coherent diagrams `F` and `G` of compact
Hausdorff spaces on a partially ordered set. The induced map of homotopy colimits sends the
point of a chain to the point of the chain with the same morphisms and parameters and the
image of the point, and reduced chains are unique. Hence:

* if every map of `φ` is injective, the induced map is injective, and a closed embedding when
  the homotopy colimit of `F` is compact; its image consists of the points over the images
  of the maps of `φ`;
* if every map of `φ` is surjective and identifies only points that it sends to the base
  point, the induced map is a collapse of the points over the preimages of the base points.

The file also restates the uniqueness of reduced chains for the points of the pieces.

## Main definitions

* `HomotopyCoherentDiagram.Chain.mapPoint φ c`: the chain `c` with the image of its point.

## Main results

* `HomotopyCoherentDiagram.Hocolim.uniqueReduced`: reduced points of pieces are not
  identified.
* `HomotopyCoherentDiagram.Hocolim.map_injective`,
  `HomotopyCoherentDiagram.Hocolim.isClosedEmbedding_map`,
  `HomotopyCoherentDiagram.Hocolim.range_map`: injective strict maps.
* `HomotopyCoherentDiagram.Hocolim.isCollapse_map`: strict maps that collapse.
-/

universe v u w w'

open CategoryTheory unitInterval

namespace HomotopyCoherentDiagram

variable {C : Type u} [Category.{v} C]

namespace Chain

variable {X : C → Type w} {X' : C → Type w'}

/-- The point of a reduced chain is not the base point. -/
theorem IsReduced.point_ne {pt : ∀ c, X c} {x y : C} {c : Chain X x y} (hc : c.IsReduced pt) :
    c.point ≠ pt x := by
  induction c with
  | nil a => exact hc
  | cons c f s ih => exact ih hc.1

/-- The chain of a point of a piece whose sequence contains no identity, whose parameters lie
strictly between `0` and `1` and whose point is not the base point is reduced. -/
theorem isReduced_ofCell {pt : ∀ c, X c} {x y : C} (p : Quiver.Path x y) (t : ℕ → I) (a : X x)
    (hp : Burnside.NoIdentity p) (ht : ∀ j, j < p.length → 0 < t j ∧ t j < 1) (ha : a ≠ pt x) :
    (ofCell p t a).IsReduced pt := by
  induction p with
  | nil => exact ha
  | cons p f ih =>
    rw [Burnside.noIdentity_cons] at hp
    exact ⟨ih hp.1 fun j hj => ht j (Nat.lt_succ_of_lt hj), (not_isIdentity_iff f).2 hp.2,
      ht p.length (Nat.lt_succ_self _)⟩

/-- The chain with the same morphisms and parameters as `c` whose point is the image of the
point of `c` under the maps `φ`. -/
def mapPoint (φ : ∀ c, X c → X' c) {x : C} : ∀ {y : C}, Chain X x y → Chain X' x y
  | _, nil a => nil (φ x a)
  | _, cons c f s => cons (mapPoint φ c) f s

variable (φ : ∀ c, X c → X' c)

/-- Moving the point of a chain along `φ` does not change its morphisms. -/
theorem path_mapPoint {x y : C} (c : Chain X x y) : (c.mapPoint φ).path = c.path := by
  induction c with
  | nil a => rfl
  | cons c f s ih => exact congrArg (fun q => Quiver.Path.cons q f) ih

/-- The point of the chain moved along `φ` is the image under `φ` of the point of the chain. -/
theorem point_mapPoint {x y : C} (c : Chain X x y) : (c.mapPoint φ).point = φ x c.point := by
  induction c with
  | nil a => rfl
  | cons c f s ih => exact ih

/-- Moving the point of a chain along `φ` does not change its parameters. -/
theorem par_mapPoint {x y : C} (c : Chain X x y) : (c.mapPoint φ).par = c.par := by
  induction c with
  | nil a => rfl
  | cons c f s ih =>
    change Function.update (c.mapPoint φ).par (c.mapPoint φ).path.length s = _
    rw [ih, path_mapPoint]
    rfl

/-- The chain with the image of the point of a reduced chain is reduced, if the image is not
the base point. -/
theorem IsReduced.mapPoint {pt : ∀ c, X c} {pt' : ∀ c, X' c} {x y : C} {c : Chain X x y}
    (hc : c.IsReduced pt) (h : φ x c.point ≠ pt' x) : (c.mapPoint φ).IsReduced pt' := by
  induction c with
  | nil a => exact h
  | cons c f s ih => exact ⟨ih hc.1 h, hc.2⟩

/-- Two chains whose images have the same morphisms and parameters and which have the same
point are equal. -/
theorem eq_of_mapPoint_eq {x y : C} {c c' : Chain X x y}
    (h : c.mapPoint φ = c'.mapPoint φ) (hpt : c.point = c'.point) : c = c' := by
  have h₁ : c.path = c'.path := by
    rw [← path_mapPoint φ c, ← path_mapPoint φ c', h]
  have h₂ : c.par = c'.par := by
    rw [← par_mapPoint φ c, ← par_mapPoint φ c', h]
  rw [← ofCell_path_par_point c, ← ofCell_path_par_point c', h₁, h₂, hpt]

end Chain

namespace Hocolim

variable {X : C → Type w} {X' : C → Type w'} [∀ c, TopologicalSpace (X c)]
  [∀ c, TopologicalSpace (X' c)] {pt : ∀ c, X c} {pt' : ∀ c, X' c}
  {F : HomotopyCoherentDiagram X pt} {G : HomotopyCoherentDiagram X' pt'}

/-- The induced map sends the point of a chain to the point of the chain with the image of
its point. -/
theorem map_toPoint (φ : StrictMap F G) {x y : C} (c : Chain X x y) :
    map φ (c.toPoint F) = (c.mapPoint fun d => φ.toFun d).toPoint G := by
  have h := mk_congr G (t := (c.mapPoint fun d => φ.toFun d).par) (t' := c.par)
    (Chain.path_mapPoint (fun d => φ.toFun d) c)
    (fun j _ => congrFun (Chain.par_mapPoint (fun d => φ.toFun d) c) j)
    (Chain.point_mapPoint (fun d => φ.toFun d) c)
  exact h.symm

/-- The image of the induced map consists of the points over the images of the maps. -/
theorem range_map (φ : StrictMap F G) :
    Set.range (map φ) = sub G fun c => Set.range (φ.toFun c) := by
  ext z
  constructor
  · rintro ⟨z₀, rfl⟩
    induction z₀ using induction_on F with
    | base => exact Or.inl rfl
    | @mk x y p t a => exact Or.inr ⟨x, y, p, t, φ.toFun x a, ⟨a, rfl⟩, rfl⟩
  · rintro (rfl | ⟨x, y, p, t, _, ⟨a, rfl⟩, rfl⟩)
    · exact ⟨(Hocolim F).pt, rfl⟩
    · exact ⟨mk F p t a, rfl⟩

variable [Quiver.IsThin C] (hC : ∀ ⦃x y : C⦄, (x ⟶ y) → (y ⟶ x) → x = y)

include hC in
/-- **Reduced points of pieces are not identified**, in the homotopy colimit of a diagram of
compact Hausdorff spaces on a partially ordered set: none of them is the base point, and two
of them with the same image in the homotopy colimit are equal. -/
theorem uniqueReduced (F : HomotopyCoherentDiagram X pt) [∀ c, T2Space (X c)]
    [∀ c, CompactSpace (X c)] : UniqueReduced F := by
  have hred : ∀ z : Cell X, IsReducedCell pt z →
      (Chain.ofCell z.1.2.2 (extendSeq z.2.1) z.2.2).IsReduced pt := fun z hz =>
    Chain.isReduced_ofCell _ _ _ hz.1
      (fun j hj => by rw [extendSeq_of_lt _ hj]; exact hz.2.1 ⟨j, hj⟩) hz.2.2
  have hpoint : ∀ z : Cell X, cellPoint F z =
      (Chain.ofCell z.1.2.2 (extendSeq z.2.1) z.2.2).toPoint F := fun z => by
    rw [Chain.toPoint_ofCell]
    exact congrArg (fun s => mk F z.1.2.2 s z.2.2)
      (funext fun j => (extendSeq_of_lt _ j.2).symm)
  refine ⟨fun z hz h => Chain.toPoint_ne_pt hC F _ (hred z hz) ((hpoint z).symm.trans h),
    fun z z' hz hz' h => ?_⟩
  have h₁ := Chain.sigma_eq_of_toPoint_eq hC F _ _ (hred z hz) (hred z' hz')
    ((hpoint z).symm.trans (h.trans (hpoint z')))
  obtain ⟨⟨x, y, p⟩, t, a⟩ := z
  obtain ⟨⟨x', y', p'⟩, t', a'⟩ := z'
  obtain rfl : x = x' := congrArg Sigma.fst h₁
  have h₂ := eq_of_heq (Sigma.mk.inj h₁).2
  obtain rfl : y = y' := congrArg Sigma.fst h₂
  have h₃ : Chain.ofCell p (extendSeq t) a = Chain.ofCell p' (extendSeq t') a' :=
    eq_of_heq (Sigma.mk.inj h₂).2
  have hp : p = p' := by
    rw [← Chain.path_ofCell p (extendSeq t) a, h₃, Chain.path_ofCell]
  subst hp
  have ha : a = a' := by
    rw [← Chain.point_ofCell p (extendSeq t) a, h₃, Chain.point_ofCell]
  subst ha
  have ht : t = t' := funext fun j => by
    have h₄ := Chain.par_ofCell p (extendSeq t) a j.2
    rw [h₃, Chain.par_ofCell p (extendSeq t') a j.2, extendSeq_of_lt _ j.2,
      extendSeq_of_lt _ j.2] at h₄
    exact h₄.symm
  rw [ht]

include hC in
/-- **A strict map of injective maps induces an injective map** of the homotopy colimits, for
diagrams on a partially ordered set and a target diagram of compact Hausdorff spaces. -/
theorem map_injective [∀ c, T2Space (X' c)] [∀ c, CompactSpace (X' c)] (φ : StrictMap F G)
    (hφ : ∀ c, Function.Injective (φ.toFun c)) : Function.Injective (map φ) := by
  have hne : ∀ {x y : C} (c : Chain X x y), c.IsReduced pt →
      (c.mapPoint fun d => φ.toFun d).IsReduced pt' := fun c hc =>
    hc.mapPoint _ fun h => hc.point_ne (hφ _ (h.trans (φ.map_pt _).symm))
  intro z z' h
  rcases eq_pt_or_eq_toPoint F z with rfl | ⟨x, y, c, hc, rfl⟩
  · rcases eq_pt_or_eq_toPoint F z' with rfl | ⟨x', y', c', hc', rfl⟩
    · rfl
    · rw [map_toPoint] at h
      exact absurd h.symm (Chain.toPoint_ne_pt hC G _ (hne c' hc'))
  · rcases eq_pt_or_eq_toPoint F z' with rfl | ⟨x', y', c', hc', rfl⟩
    · rw [map_toPoint] at h
      exact absurd h (Chain.toPoint_ne_pt hC G _ (hne c hc))
    · rw [map_toPoint, map_toPoint] at h
      have h₁ := Chain.sigma_eq_of_toPoint_eq hC G _ _ (hne c hc) (hne c' hc') h
      obtain rfl : x = x' := congrArg Sigma.fst h₁
      have h₂ := eq_of_heq (Sigma.mk.inj h₁).2
      obtain rfl : y = y' := congrArg Sigma.fst h₂
      have h₃ : (c.mapPoint fun d => φ.toFun d) = c'.mapPoint fun d => φ.toFun d :=
        eq_of_heq (Sigma.mk.inj h₂).2
      have h₄ : c.point = c'.point := hφ _ (by
        rw [← Chain.point_mapPoint (fun d => φ.toFun d) c, h₃, Chain.point_mapPoint])
      rw [Chain.eq_of_mapPoint_eq _ h₃ h₄]

include hC in
/-- A strict map of injective maps induces a closed embedding of the homotopy colimits, if the
homotopy colimit of the source is compact. -/
theorem isClosedEmbedding_map [∀ c, T2Space (X' c)] [∀ c, CompactSpace (X' c)]
    [CompactSpace (Hocolim F).right] (φ : StrictMap F G)
    (hφ : ∀ c, Function.Injective (φ.toFun c)) : Topology.IsClosedEmbedding (map φ) :=
  haveI := t2Space G hC
  (map φ).continuous.isClosedEmbedding (map_injective hC φ hφ)

include hC in
/-- **A strict map of collapses induces a collapse** of the homotopy colimits. Let every map
of the strict map `φ` be surjective and identify only points that it sends to the base point.
Then the induced map of the homotopy colimits is a quotient map that identifies exactly the
points over the preimages of the base points with each other. -/
theorem isCollapse_map [∀ c, T2Space (X' c)] [∀ c, CompactSpace (X' c)]
    [CompactSpace (Hocolim F).right] (φ : StrictMap F G)
    (hs : ∀ c, Function.Surjective (φ.toFun c))
    (hφ : ∀ c a a', φ.toFun c a = φ.toFun c a' →
      a = a' ∨ (φ.toFun c a = pt' c ∧ φ.toFun c a' = pt' c)) :
    Topology.IsCollapse (sub F fun c => {a | φ.toFun c a = pt' c}) (map φ) := by
  have := t2Space G hC
  refine ⟨(map φ).continuous.isClosedMap.isQuotientMap (map φ).continuous
    (map_surjective φ hs), fun z z' => ?_⟩
  -- the points over the preimages of the base points go to the base point
  have hA : ∀ z, z ∈ sub F (fun c => {a | φ.toFun c a = pt' c}) → map φ z = (Hocolim G).pt := by
    rintro z (rfl | ⟨x, y, p, t, a, ha, rfl⟩)
    · rfl
    · change mk G p t (φ.toFun x a) = _
      rw [show φ.toFun x a = pt' x from ha]
      exact mk_base G p t
  -- every other point is the point of a reduced chain whose image is reduced
  have hcases : ∀ z, z ∈ sub F (fun c => {a | φ.toFun c a = pt' c}) ∨
      ∃ (x y : C) (c : Chain X x y), c.IsReduced pt ∧ φ.toFun x c.point ≠ pt' x ∧
        z = c.toPoint F := by
    intro z
    rcases eq_pt_or_eq_toPoint F z with rfl | ⟨x, y, c, hc, rfl⟩
    · exact Or.inl (Or.inl rfl)
    · by_cases h : φ.toFun x c.point = pt' x
      · exact Or.inl (Or.inr ⟨x, y, c.path, _, c.point, h, rfl⟩)
      · exact Or.inr ⟨x, y, c, hc, h, rfl⟩
  constructor
  · intro h
    rcases hcases z with hz | ⟨x, y, c, hc, hcpt, rfl⟩
    · rcases hcases z' with hz' | ⟨x', y', c', hc', hcpt', rfl⟩
      · exact Or.inr ⟨hz, hz'⟩
      · rw [hA z hz, map_toPoint] at h
        exact absurd h.symm (Chain.toPoint_ne_pt hC G _ (hc'.mapPoint _ hcpt'))
    · rcases hcases z' with hz' | ⟨x', y', c', hc', hcpt', rfl⟩
      · rw [hA z' hz', map_toPoint] at h
        exact absurd h (Chain.toPoint_ne_pt hC G _ (hc.mapPoint _ hcpt))
      · rw [map_toPoint, map_toPoint] at h
        have h₁ := Chain.sigma_eq_of_toPoint_eq hC G _ _ (hc.mapPoint _ hcpt)
          (hc'.mapPoint _ hcpt') h
        obtain rfl : x = x' := congrArg Sigma.fst h₁
        have h₂ := eq_of_heq (Sigma.mk.inj h₁).2
        obtain rfl : y = y' := congrArg Sigma.fst h₂
        have h₃ : (c.mapPoint fun d => φ.toFun d) = c'.mapPoint fun d => φ.toFun d :=
          eq_of_heq (Sigma.mk.inj h₂).2
        have h₄ : φ.toFun x c.point = φ.toFun x c'.point := by
          rw [← Chain.point_mapPoint (fun d => φ.toFun d) c, h₃, Chain.point_mapPoint]
        rcases hφ x _ _ h₄ with h₅ | ⟨h₅, -⟩
        · exact Or.inl (congrArg (fun c => Chain.toPoint F c) (Chain.eq_of_mapPoint_eq _ h₃ h₅))
        · exact absurd h₅ hcpt
  · rintro (rfl | ⟨hz, hz'⟩)
    · rfl
    · rw [hA z hz, hA z' hz']

end Hocolim

end HomotopyCoherentDiagram
