import Canon.Lemmas.InfinityCat.ColimitInterchange
import Canon.Lemmas.InfinityCat.CompactObjects.Transport
import Canon.Lemmas.InfinityCat.Filtered.LeftKan
import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.InfinityCat.UniversalMapPoints
import Canon.Lemmas.InfinityCat.UpwardClosed

/-!
# Points that are locally in a given set

Let `W` be a left fibration over `B`, let `cov` be a set of edges of `B`, the covers, and `P` a set
of points of `W` closed under targets of edges.  A point is locally in `P` if an edge out of it
over a cover ends in `P`.  When covers pull back along edges of `B`, the points locally in `P` are
closed under targets of edges, and when covers compose being locally in `P` is a local property.
If `W` is the target of a universal map whose image lies in `P`, and the points locally in `P`
have the property of the universal map, then every point is locally in `P`: the stackification of
a prestack of trivial torsors consists of locally trivial ones.

## Main definitions and results

* `SSet.locallyIn`, with `SSet.subset_locallyIn`, `SSet.locallyIn_forward`,
  `SSet.locallyIn_of_cover`.
* `SSet.mem_of_cover`: the end of any edge over a given cover.
* `SSet.restricts_fullSubcomplex`: locality of a set of points stable under extension.
* `SSet.IsUniversalMapTo.mem_locallyIn`: the result for universal maps.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite InfinityCat

noncomputable section

namespace SSet

variable {B : SSet.{u}} {W : Over B}

/-- The points with an edge over a cover into `P`. -/
def locallyIn (cov : Set (B _⦋1⦌)) (W : Over B) (P : Set (W.left _⦋0⦌)) : Set (W.left _⦋0⦌) :=
  {x | ∃ (y : W.left _⦋0⦌) (e : Edge x y), W.hom.app _ e.edge ∈ cov ∧ y ∈ P}

variable {cov : Set (B _⦋1⦌)} {P : Set (W.left _⦋0⦌)}

/-- When identities are covers, points of `P` are locally in it. -/
theorem subset_locallyIn (hid : ∀ a : B _⦋0⦌, (Edge.id a).edge ∈ cov) :
    P ⊆ locallyIn cov W P := fun x hx => by
  refine ⟨x, Edge.id x, ?_, hx⟩
  have h : W.hom.app _ (Edge.id x).edge = (Edge.id (W.hom.app _ x)).edge := by
    rw [Edge.id_edge, Edge.id_edge]
    exact σ_naturality_apply W.hom 0 x
  exact h ▸ hid _

/-- If an edge out of `x` over `f` ends in a set closed under targets, so does every edge out of
`x` over an edge `g` with a triangle from `f` to `g`. -/
theorem mem_of_cover (hW : leftFibrations W.hom) (hP : ∀ x y, Edge x y → x ∈ P → y ∈ P)
    {x y z : W.left _⦋0⦌} (e : Edge x y) (e' : Edge x z) (σ : B _⦋2⦌)
    (h₂ : B.δ 2 σ = W.hom.app _ e.edge) (h₁ : B.δ 1 σ = W.hom.app _ e'.edge) (hy : y ∈ P) :
    z ∈ P := by
  obtain ⟨τ, hτ₂, hτ₁, -⟩ := hW.exists_triangle e.edge e'.edge σ
    (e.src_eq.trans e'.src_eq.symm) h₂ h₁
  exact hP y z (Edge.mk (W.left.δ 0 τ)
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) τ).symm.trans
      ((congrArg (W.left.δ 0) hτ₂).trans e.tgt_eq))
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl τ).symm.trans
      ((congrArg (W.left.δ 0) hτ₁).trans e'.tgt_eq))) hy

/-- If covers pull back along edges, the points locally in a set closed under targets are closed
under targets. -/
theorem locallyIn_forward (hW : leftFibrations W.hom) (hP : ∀ x y, Edge x y → x ∈ P → y ∈ P)
    (hbase : ∀ {a b a' : B _⦋0⦌} (f : Edge a b) (g : Edge a a'), f.edge ∈ cov →
      ∃ (b' : B _⦋0⦌) (f' : Edge a' b') (h : Edge b b') (c : Edge a b'), f'.edge ∈ cov ∧
        Nonempty (Edge.CompStruct f h c) ∧ Nonempty (Edge.CompStruct g f' c))
    (x x' : W.left _⦋0⦌) (d : Edge x x') (hx : x ∈ locallyIn cov W P) :
    x' ∈ locallyIn cov W P := by
  obtain ⟨y, e, he, hy⟩ := hx
  obtain ⟨b', f', h, c, hf', ⟨s₁⟩, ⟨s₂⟩⟩ := hbase (e.map W.hom) (d.map W.hom) he
  obtain ⟨ec, hec₁, hec⟩ := hW.exists_lift_edge x c.edge c.src_eq
  let ec' : Edge x (W.left.δ 0 ec) := Edge.mk ec hec₁ rfl
  have hz : W.left.δ 0 ec ∈ P :=
    mem_of_cover hW hP e ec' s₁.simplex s₁.d₂ (s₁.d₁.trans hec.symm) hy
  obtain ⟨τ, hτ₂, hτ₁, hτ⟩ := hW.exists_triangle d.edge ec s₂.simplex
    (d.src_eq.trans hec₁.symm) s₂.d₂ (s₂.d₁.trans hec.symm)
  refine ⟨W.left.δ 0 ec, Edge.mk (W.left.δ 0 τ) ?_ ?_, ?_, hz⟩
  · exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) τ).symm.trans
      ((congrArg (W.left.δ 0) hτ₂).trans d.tgt_eq)
  · exact (δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl τ).symm.trans
      (congrArg (W.left.δ 0) hτ₁)
  · change W.hom.app _ (W.left.δ 0 τ) ∈ cov
    rw [δ_naturality_apply, hτ, s₂.d₀]
    exact hf'

/-- If covers compose, a point with an edge over a cover to a point locally in `P` is locally
in `P`. -/
theorem locallyIn_of_cover [Quasicategory B] (hW : leftFibrations W.hom)
    (hcomp : ∀ {a b c : B _⦋0⦌} {f : Edge a b} {g : Edge b c} {fg : Edge a c},
      Edge.CompStruct f g fg → f.edge ∈ cov → g.edge ∈ cov → fg.edge ∈ cov)
    {x y : W.left _⦋0⦌} (e : Edge x y) (he : W.hom.app _ e.edge ∈ cov)
    (hy : y ∈ locallyIn cov W P) : x ∈ locallyIn cov W P := by
  have := hW.innerFibration
  have : Quasicategory W.left := quasicategory_of_innerFibration W.hom
  obtain ⟨z, e', he', hz⟩ := hy
  obtain ⟨c, ⟨s⟩⟩ := InfinityCat.exists_compStruct e e'
  exact ⟨z, c, hcomp (s.map W.hom) he he', hz⟩

/-- A point of the target of a universal map is locally in `P` when the image is in `P` and the
points locally in `P` have the property of the universal map. -/
theorem IsUniversalMapTo.mem_locallyIn [Quasicategory B] {Pr : ObjectProperty (Over B)}
    {T : Over B} {η : T ⟶ W} (hη : IsUniversalMapTo Pr η)
    (hP : ∀ x y, Edge x y → x ∈ P → y ∈ P) (hid : ∀ a : B _⦋0⦌, (Edge.id a).edge ∈ cov)
    (hbase : ∀ {a b a' : B _⦋0⦌} (f : Edge a b) (g : Edge a a'), f.edge ∈ cov →
      ∃ (b' : B _⦋0⦌) (f' : Edge a' b') (h : Edge b b') (c : Edge a b'), f'.edge ∈ cov ∧
        Nonempty (Edge.CompStruct f h c) ∧ Nonempty (Edge.CompStruct g f' c))
    (hPr : Pr (Over.mk ((fullSubcomplex W.left (locallyIn cov W P)).ι ≫ W.hom)))
    (hT : ∀ t : T.left _⦋0⦌, η.left.app _ t ∈ P) (x : W.left _⦋0⦌) :
    x ∈ locallyIn cov W P := by
  have hW : leftFibrations W.hom := hη.1
  have hfwd := locallyIn_forward hW hP hbase
  refine hη.mem _ (fun z l hl => ?_)
    (MorphismProperty.comp_mem leftHornInclusions.rlp _ _
      (leftFibrations_fullSubcomplex_ι _ hfwd) hW) hPr (fun t => subset_locallyIn hid (hT t)) x
  have := hW.innerFibration
  have : Quasicategory W.left := quasicategory_of_innerFibration W.hom
  let d : Edge (l.app _ (stdSimplex.obj₀Equiv.symm 0)) (l.app _ (stdSimplex.obj₀Equiv.symm 1)) :=
    Edge.mk (yonedaEquiv l)
      ((δ_naturality_apply l 1 _).symm.trans
        (congrArg (l.app _) (stdSimplex.obj₀Equiv.injective rfl)))
      ((δ_naturality_apply l 0 _).symm.trans
        (congrArg (l.app _) (stdSimplex.obj₀Equiv.injective rfl)))
  have hd : W.left.IsInvertibleEdge (yonedaEquiv l) := by
    refine hW.isInvertibleEdge_of_map ?_
    rw [← yonedaEquiv_comp, hl, ← Edge.toMap_id, Edge.toMap, Equiv.apply_symm_apply]
    exact ⟨(Edge.InvStruct.invStructId z).ofEq rfl⟩
  obtain ⟨I⟩ := hd
  refine ⟨hfwd _ _ d, fun h => ?_⟩
  let I' : d.InvStruct := I.ofEq rfl
  exact hfwd _ _ I'.inv h

/-- A full simplicial subset of a left fibration is local along a map when the fibration is and
every extension of a diagram in the subset lands in it. -/
theorem restricts_fullSubcomplex {K K' : Over B} (g : K ⟶ K') (S : Set (W.left _⦋0⦌))
    (hg : InfinityCat.LeftLocalization.Restricts g W)
    (h : ∀ b : K' ⟶ W, (∀ k, (g.left ≫ b.left).app _ k ∈ S) → ∀ k', b.left.app _ k' ∈ S) :
    InfinityCat.LeftLocalization.Restricts g
      (Over.mk ((fullSubcomplex W.left S).ι ≫ W.hom)) := by
  let i : (fullSubcomplex W.left S : SSet.{u}) ⟶ W.left := (fullSubcomplex W.left S).ι
  intro A C a ha
  refine InfinityCat.LeftLocalization.hasLiftingProperty_restr _ _ _ fun u v hu hv huv => ?_
  let u₀ : K'.left ⊗ A ⟶ (fullSubcomplex W.left S : SSet.{u}) := u
  let v₀ : K.left ⊗ C ⟶ (fullSubcomplex W.left S : SSet.{u}) := v
  obtain ⟨w, hw, hwu, hwv⟩ := InfinityCat.LeftLocalization.exists_extension (hg a ha)
    (u₀ ≫ i) (v₀ ≫ i) ((Category.assoc _ _ _).trans hu) ((Category.assoc _ _ _).trans hv)
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ i) huv).trans (Category.assoc _ _ _)))
  refine ⟨Subcomplex.lift w (fun m _ ⟨z, hz⟩ => hz ▸ fun q => ?_), hw, ?_, ?_⟩
  · rw [← NatTrans.naturality_apply]
    let p := (K'.left ⊗ C).map q.op z
    let b : K' ⟶ W := Over.homMk (lift (𝟙 _) (SSet.const p.2) ≫ w) (by
      rw [Category.assoc, hw, lift_fst_assoc, Category.id_comp])
    have hb : ∀ k', b.left.app _ k' = w.app _ (k', p.2) := fun k' =>
      congrArg (fun c => w.app (op ⦋0⦌) (k', c)) (SSet.const_app_vertex _ _)
    have hmem : b.left.app _ p.1 ∈ S := by
      refine h b (fun k => ?_) p.1
      let r : (K.left ⊗ C : SSet.{u}) _⦋0⦌ := (k, p.2)
      have e : b.left.app _ (g.left.app _ k) = (v₀.app _ r).1 :=
        (hb _).trans (ConcreteCategory.congr_hom (NatTrans.congr_app hwv (op ⦋0⦌)) r)
      change b.left.app _ (g.left.app _ k) ∈ S
      rw [e]
      have := (v₀.app _ r).2 (𝟙 _)
      rw [op_id, Functor.map_id_apply] at this
      exact this
    rw [hb] at hmem
    exact hmem
  · exact (cancel_mono i).1 ((Category.assoc _ _ _).trans hwu)
  · exact (cancel_mono i).1 ((Category.assoc _ _ _).trans hwv)

end SSet
