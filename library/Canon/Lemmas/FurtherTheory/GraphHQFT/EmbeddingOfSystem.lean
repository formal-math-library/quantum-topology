/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Complement
import Canon.Lemmas.FurtherTheory.GraphHQFT.OfSystem

/-!
# Embeddings of coloured graphs from systems of tracks

A coloured `G`-graph is carried into another as soon as its underlying `G`-graph is and the colours
and morphisms of both agree along one track of each stratum.  So a `G`-graph whose strata are those
of some coloured `G`-graphs embedded in it has a colouring that restricts to theirs.

## Main definitions

* `FurtherTheory.GraphHQFT.Colouring.Frame`: the colours and morphisms of a colouring are those of
  a system of tracks.
* `FurtherTheory.GraphHQFT.ColouredMappedGraph.Embedding.ofFrames`: the embedding for equal data.

## Main results

* `FurtherTheory.GraphHQFT.MappedGraph.exists_colouring`: a union of coloured graphs can be
  coloured.
* `FurtherTheory.GraphHQFT.MappedGraph.exists_colouring_of_embedding`: so can a part of one.
-/

open Set CategoryTheory MonoidalCategory TensorCat
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {P Q : MappedGraph X x} {j : P.space.W → Q.space.W}

theorem quot_cast {y y' : X} (h : y' = y) (γ τ : Path.Homotopic.Quotient x y) :
    quot φ (γ.cast rfl h) (τ.cast rfl h) = quot φ γ τ := by
  subst h
  simp

theorem MappedGraph.DiffersBy.mul_quot {q : Q.Point} {w' : ↥Q.graph.supportᶜ}
    {γ' : Path.Homotopic.Quotient q.1 w'} {p : P.Point} {w : ↥P.graph.supportᶜ}
    {γ : Path.Homotopic.Quotient p.1 w} {a : G} (h : DiffersBy φ γ' γ a) (h' : Q.map w' = P.map w)
    (τ : Path.Homotopic.Quotient x (P.map w)) :
    a * quot φ (image γ) τ = quot φ (image γ') (τ.cast rfl h') := by
  have aux : ∀ {y y' : X} (h : y = y') (α' : Path.Homotopic.Quotient x y')
      (α τ : Path.Homotopic.Quotient x y),
      φ (.op (FundamentalGroup.fromPath (α'.trans (α.symm.cast h.symm rfl)))) * quot φ α τ =
        quot φ α' (τ.cast rfl h.symm) := by
    rintro y _ rfl α' α τ
    rw [Path.Homotopic.Quotient.cast_rfl_rfl, Path.Homotopic.Quotient.cast_rfl_rfl]
    exact quot_mul φ _ _ _
  obtain ⟨h, rfl⟩ := h
  exact aux h _ _ _

namespace MappedGraph.Embedding

variable (F : P.Embedding Q j)

theorem map_arc {r' : Fin Q.graph.arcs} {r : Fin P.graph.arcs} (hr : r' = F.arc r) :
    Q.map (Q.graph.copy (.inl r')) = P.map (P.graph.copy (.inl r)) := by
  subst hr
  exact F.map_eq _ _ (F.copyPoint_eq (.inl r) _)

theorem map_coupon {c' : Fin Q.graph.coupons} {c : Fin P.graph.coupons} (hc : c' = F.coupon c) :
    Q.map (Q.graph.copy (.inr c')) = P.map (P.graph.copy (.inr c)) := by
  subst hc
  exact F.map_eq _ _ (F.copyPoint_eq (.inr c) _)

/-- Corresponding classes of paths are continued by corresponding paths. -/
theorem _root_.FurtherTheory.GraphHQFT.cast_trans {y y' z z' : X} (hy : y' = y) (hz : z' = z)
    (σ : Path.Homotopic.Quotient x y) (δ : Path y z) (δ' : Path y' z') (h : ∀ s, δ' s = δ s) :
    (σ.cast rfl hy).trans (.mk δ') = (σ.trans (.mk δ)).cast rfl hz := by
  subst hy hz
  obtain rfl : δ' = δ := Path.ext (funext h)
  simp

/-- Corresponding tracks in the target lead to corresponding tracks of the arcs of a coupon. -/
theorem imageLeg_cast {c : Fin P.graph.coupons}
    (σ : Path.Homotopic.Quotient x (P.map (P.graph.copy (.inr c)))) (top : Bool)
    (i : Fin (Q.graph.legs (F.coupon c) top).length) :
    imageLeg (σ.cast rfl (F.map_coupon rfl)) top i =
      (imageLeg σ top (i.cast (F.length_eq c top))).cast rfl
        (F.map_arc (congrArg Prod.fst (F.get_eq c top i))) :=
  cast_trans _ _ _ ((P.graph.legPath c top (i.cast (F.length_eq c top))).map P.map.continuous)
    ((Q.graph.legPath (F.coupon c) top i).map Q.map.continuous)
    fun s => F.map_eq _ _ (F.legPath_eq c top i s)

/-- Corresponding tracks in the target give the same degrees. -/
theorem imageDegree_cast {r' : Fin Q.graph.arcs} {r : Fin P.graph.arcs} (hr : r' = F.arc r)
    (τ : Path.Homotopic.Quotient x (P.map (P.graph.copy (.inl r)))) :
    imageDegree φ (τ.cast rfl (F.map_arc hr)) = imageDegree φ τ := by
  subst hr
  rw [imageDegree, imageDegree]
  refine Eq.trans (congrArg (quot φ · _) ?_) (quot_cast (F.map_arc rfl) _ _)
  exact cast_trans _ _ _ ((P.graph.meridian r).map P.map.continuous)
    ((Q.graph.meridian (F.arc r)).map Q.map.continuous)
    fun s => F.map_eq _ _ (F.arc_eq r _ (RibbonGraph.meridian_mem_box s))

end MappedGraph.Embedding

section Comparison

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {S : BraidedGCrossed k G C} (F : P.Embedding Q j)
  {τ : ∀ r, Path.Homotopic.Quotient x (P.map (P.graph.copy (.inl r)))} {U : Fin P.graph.arcs → C}
  {τ' : ∀ r, Path.Homotopic.Quotient x (Q.map (Q.graph.copy (.inl r)))} {U' : Fin Q.graph.arcs → C}
  (hτ : ∀ r, τ' (F.arc r) = (τ r).cast rfl (F.map_arc rfl)) (κ : ∀ r, U' (F.arc r) ≅ U r)

include hτ in
theorem track_cast {r' : Fin Q.graph.arcs} {r : Fin P.graph.arcs} (hr : r' = F.arc r) :
    τ' r' = (τ r).cast rfl (F.map_arc hr) := by
  subst hr
  exact hτ r

/-- The comparison of the colours of corresponding arcs. -/
def arcIso {r' : Fin Q.graph.arcs} {r : Fin P.graph.arcs} (hr : r' = F.arc r) : U' r' ≅ U r :=
  eqToIso (congrArg U' hr) ≪≫ κ r

variable {c : Fin P.graph.coupons} {σ : Path.Homotopic.Quotient x (P.map (P.graph.copy (.inr c)))}
  {σ' : Path.Homotopic.Quotient x (Q.map (Q.graph.copy (.inr (F.coupon c))))}
  (hσ : σ' = σ.cast rfl (F.map_coupon rfl)) (top : Bool)

include hτ hσ in
theorem quot_imageLeg (i : Fin (Q.graph.legs (F.coupon c) top).length) :
    quot φ (MappedGraph.imageLeg σ' top i) (τ' _) =
      quot φ (MappedGraph.imageLeg σ top (i.cast (F.length_eq c top))) (τ _) := by
  rw [hσ, F.imageLeg_cast, track_cast F hτ (congrArg Prod.fst (F.get_eq c top i)), quot_cast]

/-- The comparison of the colours of corresponding arcs of a coupon. -/
def armIso (i : Fin (Q.graph.legs (F.coupon c) top).length) :
    (S.action.F (quot φ (MappedGraph.imageLeg σ' top i) (τ' _))).obj
        (U' ((Q.graph.legs (F.coupon c) top).get i).1) ≅
      (𝟭 C).obj ((S.action.F (quot φ (MappedGraph.imageLeg σ top (i.cast (F.length_eq c top)))
        (τ _))).obj (U ((P.graph.legs c top).get (i.cast (F.length_eq c top))).1)) :=
  (S.action.congrIso (quot_imageLeg F hτ hσ top i)).app _ ≪≫
    (S.action.F _).mapIso (arcIso F κ (congrArg Prod.fst (F.get_eq c top i)))

variable {u : Precolouring S φ P.toGGraph} {u' : Precolouring S φ Q.toGGraph} (f : u.Frame τ U)
  (f' : u'.Frame τ' U')

section

variable {q : Q.Point} {r' : Fin Q.graph.arcs} (γ' : Q.Track q (.inl r')) {p : P.Point}
  {r : Fin P.graph.arcs} (γ : P.Track p (.inl r)) (hr : r' = F.arc r) (a : G)
  (ha : MappedGraph.DiffersBy φ γ' γ a)

/-- The comparison of the colours along corresponding tracks. -/
def trackIso : u'.colour γ' ≅ (S.action.F a).obj (u.colour γ) :=
  S.action.rightDivIso (by rw [ha.mul_quot (F.map_arc hr) (τ r), ← track_cast F hτ hr])
    (transIso (Functor.leftUnitor _) (f'.iso γ' _ rfl) (arcIso F κ hr)) (f.iso γ _ rfl)

theorem compIso_trackIso (h) :
    S.action.compIso h (trackIso F hτ κ f f' γ' γ hr a ha) (f.iso γ _ rfl) =
      transIso (Functor.leftUnitor _) (f'.iso γ' _ rfl) (arcIso F κ hr) :=
  S.action.compIso_rightDivIso _ _ _

end

variable {q : Q.Point} (γ' : Q.Track q (.inr (F.coupon c))) {p : P.Point} (γ : P.Track p (.inr c))
  {a b d : G}
  (ha : MappedGraph.DiffersBy φ γ' γ a) (hb : quot φ (MappedGraph.image γ) σ = b)
  (hd : quot φ (MappedGraph.image γ') σ' = d) (h : a * b = d)

variable {w : ∀ {q : Q.Point} {r' : Fin Q.graph.arcs} (γ' : Q.Track q (.inl r')) {p : P.Point}
    {r : Fin P.graph.arcs} (γ : P.Track p (.inl r)) (_ : r' = F.arc r) (a : G)
    (_ : MappedGraph.DiffersBy φ γ' γ a), u'.colour γ' ≅ (S.action.F a).obj (u.colour γ)}
  (hw : ∀ {q : Q.Point} {r' : Fin Q.graph.arcs} (γ' : Q.Track q (.inl r')) {p : P.Point}
    {r : Fin P.graph.arcs} (γ : P.Track p (.inl r)) (hr : r' = F.arc r) (a : G)
    (ha : MappedGraph.DiffersBy φ γ' γ a) (h), S.action.compIso h (w γ' γ hr a ha) (f.iso γ _ rfl) =
      transIso (Functor.leftUnitor _) (f'.iso γ' _ rfl) (arcIso F κ hr))

include hw in
theorem compIso_leg (i : Fin (Q.graph.legs (F.coupon c) top).length) :
    S.action.compIso h (w (GGraph.leg γ' top i)
        (GGraph.leg γ top (i.cast (F.length_eq c top))) (congrArg Prod.fst (F.get_eq c top i)) a
        (ha.leg F top i)) (f.leg σ γ b hb top (i.cast (F.length_eq c top))) =
      transIso (Functor.leftUnitor _) (f'.leg σ' γ' d hd top i) (armIso F hτ κ hσ top i) := by
  have h₁ : b * quot φ (MappedGraph.imageLeg σ top (i.cast (F.length_eq c top))) (τ _) =
      quot φ (MappedGraph.image (GGraph.leg γ top (i.cast (F.length_eq c top)))) (τ _) := by
    rw [← hb, MappedGraph.quot_leg]
  have h₂ : d * quot φ (MappedGraph.imageLeg σ' top i) (τ' _) =
      quot φ (MappedGraph.image (GGraph.leg γ' top i)) (τ' _) := by
    rw [← hd, MappedGraph.quot_leg]
  have h₃ : d * quot φ (MappedGraph.imageLeg σ top (i.cast (F.length_eq c top))) (τ _) =
      quot φ (MappedGraph.image (GGraph.leg γ' top i)) (τ' _) := by
    rw [← h₂, quot_imageLeg F hτ hσ top i]
  refine S.action.compIso_left_inj h₃ (Iso.refl _) ?_
  rw [S.action.compIso_assoc _ _ _ h h₃ h₁ (by rw [← h₁, ← mul_assoc, h, h₃]), f.compIso_leg_refl,
    hw]
  exact (S.action.compIso_splitIso_congrIso (quot_imageLeg F hτ hσ top i) h₃ h₂ _ _).symm

variable [RightRigidCategory C]

/-- The comparison of the objects of corresponding bases. -/
def systemIso : systemObj φ S τ' U' σ' top ≅ systemObj φ S τ U σ top :=
  tensorIso (𝟭 C) (F.length_eq c top) fun i => signedIso (𝟭 C) (armIso F hτ κ hσ top i)
    (by rw [F.get_eq]; rfl)

end Comparison

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] {S : BraidedGCrossed k G C}

section Frame

variable {P : MappedGraph X x} (τ : ∀ r, Path.Homotopic.Quotient x (P.map (P.graph.copy (.inl r))))
  (U : Fin P.graph.arcs → C)
  (σ : ∀ c, Path.Homotopic.Quotient x (P.map (P.graph.copy (.inr c))))
  (m : ∀ c, systemObj φ S τ U (σ c) false ⟶ systemObj φ S τ U (σ c) true)

/-- The colours and the morphisms of the colouring `u` are those of the systems of tracks `τ` and
`σ` in the target with the colours `U` and the morphisms `m`. -/
structure Colouring.Frame (u : Colouring S φ P.toGGraph) extends u.toPrecolouring.Frame τ U where
  hom_eq {p : P.Point} {c : Fin P.graph.coupons} (γ : P.Track p (.inr c)) (a : G)
    (ha : quot φ (MappedGraph.image γ) (σ c) = a) :
    u.hom γ ≫ (toFrame.baseIso (σ c) γ a ha true).hom =
      (toFrame.baseIso (σ c) γ a ha false).hom ≫ (S.action.F a).map (m c)

/-- The colouring given by a system of tracks has the colours and morphisms of this system. -/
def Colouring.frameOfSystem
    (hU : ∀ r, S.grading.component (MappedGraph.imageDegree φ (τ r)) (U r)) :
    (Colouring.ofSystem φ S τ U hU σ m).Frame τ U σ m where
  toFrame := Precolouring.frameOfSystem φ S τ U hU
  hom_eq {_ c} γ a ha := by
    subst ha
    simp [ofSystem]

end Frame

section OfTracks

variable {P : MappedGraph X x} (u : Colouring S φ P.toGGraph) {p : P.graph.Stratum → P.Point}
  (t : ∀ e, P.Track (p e) e)

/-- The object of a base of a coupon along its track is that of the system of tracks. -/
def Colouring.baseIsoOfTracks (c : Fin P.graph.coupons) (top : Bool) :
    u.base (t (.inr c)) top ≅ (S.action.F 1).obj
      (systemObj φ S (fun r => MappedGraph.image (t (.inl r))) (fun r => u.colour (t (.inl r)))
        (MappedGraph.image (t (.inr c))) top) :=
  (u.frameOfTracks fun r => t (.inl r)).baseIso _ (t (.inr c)) 1 (quot_self φ _) top

/-- The morphism of a coupon along its track. -/
def Colouring.homOfTracks (c : Fin P.graph.coupons) :
    systemObj φ S (fun r => MappedGraph.image (t (.inl r))) (fun r => u.colour (t (.inl r)))
        (MappedGraph.image (t (.inr c))) false ⟶
      systemObj φ S (fun r => MappedGraph.image (t (.inl r))) (fun r => u.colour (t (.inl r)))
        (MappedGraph.image (t (.inr c))) true :=
  S.action.unitIso.inv.app _ ≫ (u.baseIsoOfTracks t c false).inv ≫ u.hom (t (.inr c)) ≫
    (u.baseIsoOfTracks t c true).hom ≫ S.action.unitIso.hom.app _

/-- Every colouring has the colours and morphisms of a system of tracks. -/
def Colouring.frameOfTracks :
    u.Frame (fun r => MappedGraph.image (t (.inl r))) (fun r => u.colour (t (.inl r)))
      (fun c => MappedGraph.image (t (.inr c))) (u.homOfTracks t) where
  toFrame := u.toPrecolouring.frameOfTracks fun r => t (.inl r)
  hom_eq {_ c} γ a ha := by
    have h₁ : u.hom (t (.inr c)) ≫ (u.baseIsoOfTracks t c true).hom =
        (u.baseIsoOfTracks t c false).hom ≫ (S.action.F 1).map (u.homOfTracks t c) :=
      S.action.comp_hom_one _ _ _
    have h₂ := u.hom_natural (γ.trans (t (.inr c)).symm) (t (.inr c)) γ
      (MappedGraph.trans_symm_trans _ _) a ((MappedGraph.elem_trans_symm φ _ _).trans ha)
    have h₃ := fun top => (u.toPrecolouring.frameOfTracks fun r => t (.inl r)).compIso_baseIso
      (MappedGraph.image (t (.inr c))) (γ.trans (t (.inr c)).symm) (t (.inr c)) γ
      (MappedGraph.trans_symm_trans _ _) ((MappedGraph.elem_trans_symm φ _ _).trans ha)
      (quot_self φ _) ha (mul_one a) top
    rw [← h₃, ← h₃]
    exact comp_transIso_hom _ h₂ h₁

end OfTracks

variable {P Q : ColouredMappedGraph S φ} {j : P.space.W → Q.space.W}
  (F : P.toMappedGraph.Embedding Q.toMappedGraph j)
  {τ : ∀ r, Path.Homotopic.Quotient x (P.map (P.graph.copy (.inl r)))} {U : Fin P.graph.arcs → C}
  {σ : ∀ c, Path.Homotopic.Quotient x (P.map (P.graph.copy (.inr c)))}
  {m : ∀ c, systemObj φ S τ U (σ c) false ⟶ systemObj φ S τ U (σ c) true}
  (f : P.colouring.Frame τ U σ m)
  {τ' : ∀ r, Path.Homotopic.Quotient x (Q.map (Q.graph.copy (.inl r)))} {U' : Fin Q.graph.arcs → C}
  {σ' : ∀ c, Path.Homotopic.Quotient x (Q.map (Q.graph.copy (.inr c)))}
  {m' : ∀ c, systemObj φ S τ' U' (σ' c) false ⟶ systemObj φ S τ' U' (σ' c) true}
  (f' : Q.colouring.Frame τ' U' σ' m')
  (hτ : ∀ r, τ' (F.arc r) = (τ r).cast rfl (F.map_arc rfl)) (κ : ∀ r, U' (F.arc r) ≅ U r)
  (hσ : ∀ c, σ' (F.coupon c) = (σ c).cast rfl (F.map_coupon rfl))

theorem compIso_baseIso (f : P.colouring.toPrecolouring.Frame τ U)
    (f' : Q.colouring.toPrecolouring.Frame τ' U')
    {w : ∀ {q : Q.Point} {r' : Fin Q.graph.arcs} (γ' : Q.Track q (.inl r')) {p : P.Point}
      {r : Fin P.graph.arcs} (γ : P.Track p (.inl r)) (_ : r' = F.arc r) (a : G)
      (_ : MappedGraph.DiffersBy φ γ' γ a),
      Q.colouring.colour γ' ≅ (S.action.F a).obj (P.colouring.colour γ)}
    (hw : ∀ {q : Q.Point} {r' : Fin Q.graph.arcs} (γ' : Q.Track q (.inl r')) {p : P.Point}
      {r : Fin P.graph.arcs} (γ : P.Track p (.inl r)) (hr : r' = F.arc r) (a : G)
      (ha : MappedGraph.DiffersBy φ γ' γ a) (h), S.action.compIso h (w γ' γ hr a ha)
        (f.iso γ _ rfl) =
        transIso (Functor.leftUnitor _) (f'.iso γ' _ rfl) (arcIso F κ hr))
    {q : Q.Point} {p : P.Point} {c : Fin P.graph.coupons}
    (γ' : Q.Track q (.inr (F.coupon c))) (γ : P.Track p (.inr c)) {a b d : G}
    (ha : MappedGraph.DiffersBy φ γ' γ a) (hb : quot φ (MappedGraph.image γ) (σ c) = b)
    (hd : quot φ (MappedGraph.image γ') (σ' (F.coupon c)) = d) (h : a * b = d) (top : Bool) :
    S.action.compIso h (F.baseIso w γ' γ a ha top) (f.baseIso (σ c) γ b hb top) =
      transIso (Functor.leftUnitor _) (f'.baseIso (σ' _) γ' d hd top)
        (systemIso F hτ κ (hσ c) top) := by
  refine (tensorIso_transIso (S.action.mulIso h) (F.length_eq c top) rfl (F.length_eq c top) _
    _).symm.trans (Eq.trans (congrArg (tensorIso _ (F.length_eq c top)) (funext fun i => ?_))
      (tensorIso_transIso (Functor.leftUnitor (S.action.F d)) rfl (F.length_eq c top)
        (F.length_eq c top) _ _))
  have he : (((Q.graph.legs (F.coupon c) top).get i).2 != top) =
      (((P.graph.legs c top).get (i.cast (F.length_eq c top))).2 != top) := by
    rw [F.get_eq]; rfl
  refine (signedIso_transIso (S.action.mulIso h) _ _ he rfl he).symm.trans (Eq.trans ?_
    (signedIso_transIso (Functor.leftUnitor (S.action.F d)) _ _ rfl he he))
  exact congrArg (signedIso _ · he) (compIso_leg F hτ κ (hσ c) top f f' γ' γ ha hb hd h hw i)

/-- **The embedding of a coloured graph into one with the same colours and morphisms along a system
of tracks.** -/
def ColouredMappedGraph.Embedding.ofFrames
    (hm : ∀ c, m' (F.coupon c) ≫ (systemIso F hτ κ (hσ c) true).hom =
      (systemIso F hτ κ (hσ c) false).hom ≫ m c) : ColouredMappedGraph.Embedding P Q j where
  toGraphEmbedding := F
  iso := trackIso F hτ κ f.toFrame f'.toFrame
  iso_left {q q' r'} β γ' γ'' hγ p r γ hr a b hb ha hba := by
    have h₁ : a * quot φ (MappedGraph.image γ) (τ r) = quot φ (MappedGraph.image γ') (τ' r') := by
      rw [ha.mul_quot (F.map_arc hr) (τ r), ← track_cast F hτ hr]
    have h₂ : b * a * quot φ (MappedGraph.image γ) (τ r) = quot φ (MappedGraph.image γ'')
      (τ' r') := by
      rw [hba.mul_quot (F.map_arc hr) (τ r), ← track_cast F hτ hr]
    rw [← S.action.compIso_rfl]
    refine S.action.compIso_left_inj h₂ (f.iso γ _ rfl) ?_
    rw [compIso_trackIso, S.action.compIso_assoc _ _ _ rfl h₂ h₁
      (by rw [← h₁, ← mul_assoc, h₂]), compIso_trackIso, S.action.compIso_transIso,
      f'.compIso_iso]
  iso_right {q r'} γ' {p p' r} β γ γ'' hγ hr a b hb ha hab := by
    have h₁ : b * quot φ (MappedGraph.image γ) (τ r) = quot φ (MappedGraph.image γ'') (τ r) := by
      rw [← hb, MappedGraph.elem_mul_quot, hγ]
    have h₂ : a * b * quot φ (MappedGraph.image γ) (τ r) = quot φ (MappedGraph.image γ')
      (τ' r') := by
      rw [hab.mul_quot (F.map_arc hr) (τ r), ← track_cast F hτ hr]
    rw [← S.action.compIso_rfl]
    refine S.action.compIso_left_inj h₂ (f.iso γ _ rfl) ?_
    rw [compIso_trackIso, S.action.compIso_assoc _ _ _ rfl h₂ h₁
      (by rw [← h₁, ← mul_assoc, h₂]), f.compIso_iso _ _ _ _ _ _ _ _ _ rfl,
      compIso_trackIso]
  hom_natural {q p c} γ' γ a ha := by
    have h : a * quot φ (MappedGraph.image γ) (σ c) = quot φ (MappedGraph.image γ')
      (σ' (F.coupon c)) := by
      rw [ha.mul_quot (F.map_coupon rfl) (σ c), hσ]
    refine S.action.comp_hom_eq h (f.hom_eq γ _ rfl) ?_
    have hb := fun top => compIso_baseIso F hτ κ hσ _ _
      (compIso_trackIso F hτ κ f.toFrame f'.toFrame) γ' γ ha rfl rfl h top
    rw [hb, hb]
    exact comp_transIso_hom _ (f'.hom_eq γ' _ rfl) (hm c)

theorem MappedGraph.imageDegree_image {P : MappedGraph X x} {p : P.Point} {r : Fin P.graph.arcs}
    (γ : P.Track p (.inl r)) : imageDegree φ (image γ) = GGraph.degree φ γ := by
  rw [degree_eq φ γ (image γ), quot_self]
  simp

/-- The comparison of bases for any name of the coupon. -/
def systemIsoOf {P Q : MappedGraph X x} {j : P.space.W → Q.space.W} (F : P.Embedding Q j)
    {τ : ∀ r, Path.Homotopic.Quotient x (P.map (P.graph.copy (.inl r)))}
    {U : Fin P.graph.arcs → C}
    {τ' : ∀ r, Path.Homotopic.Quotient x (Q.map (Q.graph.copy (.inl r)))}
    {U' : Fin Q.graph.arcs → C}
    (hτ : ∀ r, τ' (F.arc r) = (τ r).cast rfl (F.map_arc rfl)) (κ : ∀ r, U' (F.arc r) ≅ U r)
    {c : Fin P.graph.coupons} {c' : Fin Q.graph.coupons} (hc : c' = F.coupon c)
    {σ : Path.Homotopic.Quotient x (P.map (P.graph.copy (.inr c)))}
    {σ' : Path.Homotopic.Quotient x (Q.map (Q.graph.copy (.inr c')))}
    (hσ : σ' = σ.cast rfl (F.map_coupon hc)) (top : Bool) :
    systemObj φ S τ' U' σ' top ≅ systemObj φ S τ U σ top := by
  subst hc
  exact systemIso F hτ κ hσ top

/-- **The colouring of a glued graph.**  A `G`-graph that is the union of the images of coloured
`G`-graphs has a colouring that restricts to theirs, made from chosen tracks in the pieces. -/
theorem MappedGraph.exists_colouring_of_tracks {ι : Type*} (Q : MappedGraph X x)
    (P : ι → ColouredMappedGraph S φ)
    (j : ∀ i, (P i).space.W → Q.space.W) (F : ∀ i, (P i).toMappedGraph.Embedding Q (j i))
    (hF : Function.Bijective fun e : Σ i, (P i).graph.Stratum => (F e.1).stratum e.2)
    {p : ∀ i, (P i).graph.Stratum → (P i).Point} (t : ∀ i e, (P i).Track (p i e) e) :
    ∃ u : Colouring S φ Q.toGGraph, (∀ i r {q : Q.Point} (γ : Q.Track q (.inl ((F i).arc r))) a,
      DiffersBy φ γ (t i (.inl r)) a →
        u.colour γ = (S.action.F a).obj ((P i).colouring.colour (t i (.inl r)))) ∧
      ∀ i, ∃ E : (P i).Embedding { Q with colouring := u } (j i), E.toGraphEmbedding = F i := by
  have harc : Function.Bijective fun a : Σ i, Fin (P i).graph.arcs => (F a.1).arc a.2 := by
    refine ⟨fun ⟨i, a⟩ ⟨i', a'⟩ h => ?_, fun r => ?_⟩
    · obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1
        (@hF.1 ⟨i, .inl a⟩ ⟨i', .inl a'⟩ (congrArg Sum.inl h))
      exact congrArg _ (Sum.inl_injective (eq_of_heq h'))
    · obtain ⟨⟨i, e | e⟩, he⟩ := hF.2 (.inl r)
      · exact ⟨⟨i, e⟩, Sum.inl_injective he⟩
      · cases he
  have hcoupon : Function.Bijective fun a : Σ i, Fin (P i).graph.coupons => (F a.1).coupon a.2 := by
    refine ⟨fun ⟨i, a⟩ ⟨i', a'⟩ h => ?_, fun r => ?_⟩
    · obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1
        (@hF.1 ⟨i, .inr a⟩ ⟨i', .inr a'⟩ (congrArg Sum.inr h))
      exact congrArg _ (Sum.inr_injective (eq_of_heq h'))
    · obtain ⟨⟨i, e | e⟩, he⟩ := hF.2 (.inr r)
      · cases he
      · exact ⟨⟨i, e⟩, Sum.inr_injective he⟩
  choose a ha using harc.2
  choose b hb using hcoupon.2
  let τ' : ∀ r, Path.Homotopic.Quotient x (Q.map (Q.graph.copy (.inl r))) := fun r =>
    (image (t (a r).1 (.inl (a r).2))).cast rfl ((F (a r).1).map_arc (ha r).symm)
  let U' : Fin Q.graph.arcs → C := fun r => (P (a r).1).colouring.colour (t (a r).1 (.inl (a r).2))
  let σ' : ∀ c, Path.Homotopic.Quotient x (Q.map (Q.graph.copy (.inr c))) := fun c =>
    (image (t (b c).1 (.inr (b c).2))).cast rfl ((F (b c).1).map_coupon (hb c).symm)
  have hτ : ∀ i r, τ' ((F i).arc r) = (image (t i (.inl r))).cast rfl ((F i).map_arc rfl) := by
    intro i r
    have key : ∀ (s : Σ i, Fin (P i).graph.arcs) (hs : (F i).arc r = (F s.1).arc s.2),
        (image (t s.1 (.inl s.2))).cast rfl ((F s.1).map_arc hs) =
          (image (t i (.inl r))).cast rfl ((F i).map_arc rfl) := by
      intro s hs
      obtain rfl : s = ⟨i, r⟩ := harc.1 hs.symm
      rfl
    exact key _ (ha _).symm
  have hU : ∀ i r, U' ((F i).arc r) = (P i).colouring.colour (t i (.inl r)) := by
    intro i r
    have key : ∀ (s : Σ i, Fin (P i).graph.arcs) (hs : (F i).arc r = (F s.1).arc s.2),
        (P s.1).colouring.colour (t s.1 (.inl s.2)) = (P i).colouring.colour (t i (.inl r)) := by
      intro s hs
      obtain rfl : s = ⟨i, r⟩ := harc.1 hs.symm
      rfl
    exact key _ (ha _).symm
  have hσ : ∀ i c, σ' ((F i).coupon c) =
      (image (t i (.inr c))).cast rfl ((F i).map_coupon rfl) := by
    intro i c
    have key : ∀ (s : Σ i, Fin (P i).graph.coupons) (hs : (F i).coupon c = (F s.1).coupon s.2),
        (image (t s.1 (.inr s.2))).cast rfl ((F s.1).map_coupon hs) =
          (image (t i (.inr c))).cast rfl ((F i).map_coupon rfl) := by
      intro s hs
      obtain rfl : s = ⟨i, c⟩ := hcoupon.1 hs.symm
      rfl
    exact key _ (hb _).symm
  have hdeg : ∀ r, S.grading.component (imageDegree φ (τ' r)) (U' r) := by
    intro r
    rw [(F (a r).1).imageDegree_cast (ha r).symm, imageDegree_image]
    exact (P (a r).1).colouring.colour_mem _
  let iso := fun i c c' (hc : c' = (F i).coupon c) (top : Bool) =>
    systemIsoOf (φ := φ) (S := S) (F i) (hτ i) (fun r => eqToIso (hU i r)) hc
      (σ := image (t i (.inr c))) (σ' := σ' c') (by subst hc; exact hσ i c) top
  let m' : ∀ c, systemObj φ S τ' U' (σ' c) false ⟶ systemObj φ S τ' U' (σ' c) true := fun c =>
    (iso (b c).1 (b c).2 c (hb c).symm false).hom ≫
      (P (b c).1).colouring.homOfTracks (t (b c).1) (b c).2 ≫
        (iso (b c).1 (b c).2 c (hb c).symm true).inv
  refine ⟨Colouring.ofSystem φ S τ' U' hdeg σ' m', fun i r q γ a ha => ?_, fun i =>
    ⟨.ofFrames (F i) ((P i).colouring.frameOfTracks (t i))
      (Colouring.frameOfSystem τ' U' σ' m' hdeg) (hτ i) (fun r => eqToIso (hU i r)) (hσ i)
      fun c => ?_, rfl⟩⟩
  · have h := ha.mul_quot ((F i).map_arc rfl) (image (t i (.inl r)))
    rw [quot_self, mul_one, ← hτ] at h
    rw [h, ← hU]
    rfl
  have key : ∀ (s : Σ i, Fin (P i).graph.coupons) (hs : (F i).coupon c = (F s.1).coupon s.2),
      ((iso s.1 s.2 _ hs false).hom ≫ (P s.1).colouring.homOfTracks (t s.1) s.2 ≫
          (iso s.1 s.2 _ hs true).inv) ≫ (iso i c _ rfl true).hom =
        (iso i c _ rfl false).hom ≫ (P i).colouring.homOfTracks (t i) c := by
    intro s hs
    obtain rfl : s = ⟨i, c⟩ := hcoupon.1 hs.symm
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact key _ (hb _).symm

/-- A `G`-graph that is the union of the images of coloured `G`-graphs has a colouring that
restricts to theirs. -/
theorem MappedGraph.exists_colouring {ι : Type*} (Q : MappedGraph X x)
    (P : ι → ColouredMappedGraph S φ)
    (j : ∀ i, (P i).space.W → Q.space.W) (F : ∀ i, (P i).toMappedGraph.Embedding Q (j i))
    (hF : Function.Bijective fun e : Σ i, (P i).graph.Stratum => (F e.1).stratum e.2) :
    ∃ u : Colouring S φ Q.toGGraph, ∀ i, ∃ E : (P i).Embedding { Q with colouring := u } (j i),
      E.toGraphEmbedding = F i := by
  choose p t using fun i e => (P i).exists_track e
  obtain ⟨u, -, hu⟩ := Q.exists_colouring_of_tracks P j F hF fun i e => (t i e).some
  exact ⟨u, hu⟩

/-- **A `G`-graph inside a coloured one has the restricted colouring.** -/
theorem MappedGraph.exists_colouring_of_embedding (P : MappedGraph X x)
    (Q : ColouredMappedGraph S φ)
    (j : P.space.W → Q.space.W) (F : P.Embedding Q.toMappedGraph j) :
    ∃ u : Colouring S φ P.toGGraph, ∃ E : ColouredMappedGraph.Embedding
      { P with colouring := u } Q j,
      E.toGraphEmbedding = F := by
  choose p t using fun e => Q.exists_track e
  replace t := fun e => (t e).some
  let τ : ∀ r, Path.Homotopic.Quotient x (P.map (P.graph.copy (.inl r))) := fun r =>
    (image (t (.inl (F.arc r)))).cast rfl (F.map_arc rfl).symm
  let U : Fin P.graph.arcs → C := fun r => Q.colouring.colour (t (.inl (F.arc r)))
  let σ : ∀ c, Path.Homotopic.Quotient x (P.map (P.graph.copy (.inr c))) := fun c =>
    (image (t (.inr (F.coupon c)))).cast rfl (F.map_coupon rfl).symm
  have hτ : ∀ r, image (t (.inl (F.arc r))) = (τ r).cast rfl (F.map_arc rfl) := fun r => by
    simp [τ]
  have hσ : ∀ c, image (t (.inr (F.coupon c))) = (σ c).cast rfl (F.map_coupon rfl) := fun c => by
    simp [σ]
  have hdeg : ∀ r, S.grading.component (imageDegree φ (τ r)) (U r) := by
    intro r
    rw [← F.imageDegree_cast rfl, ← hτ, imageDegree_image]
    exact Q.colouring.colour_mem _
  let iso := fun c => systemIso F (φ := φ) (S := S) (τ' := fun r => image (t (.inl r)))
    (U' := fun r => Q.colouring.colour (t (.inl r))) hτ (fun r => Iso.refl (U r)) (hσ c)
  let m : ∀ c, systemObj φ S τ U (σ c) false ⟶ systemObj φ S τ U (σ c) true := fun c =>
    (iso c false).inv ≫ Q.colouring.homOfTracks t (F.coupon c) ≫ (iso c true).hom
  exact ⟨Colouring.ofSystem φ S τ U hdeg σ m, .ofFrames F (Colouring.frameOfSystem τ U σ m hdeg)
    (Q.colouring.frameOfTracks t) hτ (fun r => Iso.refl (U r)) hσ fun c => by simp [m, iso], rfl⟩

end FurtherTheory.GraphHQFT
