/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.ColourSum
import Canon.Lemmas.FurtherTheory.GraphHQFT.Isomorphism
import Canon.Lemmas.FurtherTheory.GraphHQFT.PageGauge
import Canon.Lemmas.FurtherTheory.GraphHQFT.RowRename
import Canon.Lemmas.FurtherTheory.GraphHQFT.TurnGauge

/-!
# Drawings with other tracks

The tracks of the arcs in a drawing of a surgery presentation may be replaced by any others.  The
labels of the drawing are divided by the elements of the detours between both, and the value stays
the same.

## Main definitions

* `FurtherTheory.GraphHQFT.SurgeryPresentation.Drawing.changeTracks`: the drawing with other tracks.

## Main results

* `FurtherTheory.GraphHQFT.SurgeryPresentation.Drawing.value_changeTracks`: it has the same value.
-/

open Set CategoryTheory MonoidalCategory TensorCat DefectTQFT HQFT

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  (φ : FundamentalGroup.Concat X x ≃* G)

namespace GGraph

variable {P : GGraph X x}

/-- The element of the detour between two tracks of a stratum. -/
def between (t s : P.TrackSystem) (e : P.graph.Stratum) : G :=
  elem φ ((t e).2.trans (s e).2.symm)

/-- The elements by which the labels of arcs and link components are divided when the tracks `s`
are replaced by `t`. -/
def shift (t s : P.TrackSystem) (l : ℕ) (a : (Fin P.graph.arcs ⊕ Fin l) × Bool) : G :=
  Sum.elim (fun r => between φ t s (.inl r)) (fun _ => 1) a.1

/-- The elements at the turns, divided by those between the tracks. -/
def shiftTurn (t s : P.TrackSystem) (turn : P.graph.Turn → G × Bool) (a : P.graph.Turn) :
    G × Bool :=
  ((turn a).1 * (between φ t s (.inl a.1.1))⁻¹, (turn a).2)

variable {φ}

/-- The labels for other tracks. -/
theorem labels_gauge {t s : P.TrackSystem} (h : ∀ c, between φ t s (.inr c) = 1)
    (turn : P.graph.Turn → G × Bool) {l : ℕ} (top : Bool) : ∀ c : P.Box l,
    labels φ t (shiftTurn φ t s turn) top c =
      (labels φ s turn top c).map (gaugeLabel (shift φ t s l))
  | .inl (.inl c) => by
    obtain ⟨P, rfl⟩ := P.exists_mappedGraph
    rw [labels, labels, List.map_ofFn]
    refine congrArg List.ofFn (funext fun i => Prod.ext ?_ rfl)
    have hc := h c
    simp only [between, MappedGraph.elem_trans_symm] at hc
    simp only [Function.comp_apply, gaugeLabel, shift, Sum.elim_inl, between,
      MappedGraph.elem_trans_symm]
    let τ := fun r => MappedGraph.image (P := P) (t (.inl r)).2
    have ht := MappedGraph.quot_leg φ τ (t (.inr c)).2 (MappedGraph.image (s (.inr c)).2) top i
    have hs := MappedGraph.quot_leg φ τ (s (.inr c)).2 (MappedGraph.image (s (.inr c)).2) top i
    rw [hc, one_mul] at ht
    rw [quot_self, one_mul] at hs
    rw [quot_inv, quot_mul]
    exact ht.symm.trans hs
  | .inl (.inr a) => by
    rw [labels, labels]
    cases a.1.2 == top <;> rfl
  | .inr i => by simp [labels, gaugeLabel, shift]

/-- The degrees of the arcs for other tracks. -/
theorem degree_gauge (t s : P.TrackSystem) (r : Fin P.graph.arcs) :
    degree φ (t (.inl r)).2 =
      between φ t s (.inl r) * degree φ (s (.inl r)).2 * (between φ t s (.inl r))⁻¹ := by
  obtain ⟨P, rfl⟩ := P.exists_mappedGraph
  have hs := MappedGraph.degree_eq φ (s (.inl r)).2 (MappedGraph.image (s (.inl r)).2)
  rw [quot_self, one_mul, inv_one, mul_one] at hs
  rw [between, MappedGraph.elem_trans_symm, hs]
  exact MappedGraph.degree_eq φ (t (.inl r)).2 (MappedGraph.image (s (.inl r)).2)

end GGraph

/-- Classes that differ by the neutral element are equal. -/
theorem eq_of_quot_eq_one {y : X} {γ τ : Path.Homotopic.Quotient x y} (h : quot φ γ τ = 1) :
    γ = τ := by
  rw [quot, ← map_one φ, φ.injective.eq_iff] at h
  have h' : γ.trans τ.symm = .refl x := congrArg (fun a => FundamentalGroup.toPath a.unop) h
  rw [← Path.Homotopic.Quotient.trans_refl γ, ← Path.Homotopic.Quotient.symm_trans τ,
    ← Path.Homotopic.Quotient.trans_assoc, h', Path.Homotopic.Quotient.refl_trans]

/-- Tracks with the neutral element between them have the same images. -/
theorem GGraph.image_eq_of_between {P : GGraph X x} {t s : P.TrackSystem} {e : P.graph.Stratum}
    (h : between φ t s e = 1) (g : P.mapClass.Rep) : image g (t e).2 = image g (s e).2 :=
  eq_of_quot_eq_one φ ((MappedGraph.elem_trans_symm φ (P := { P with
    map := g.1.1, map_basepoint := g.1.2, mk_map := g.2 }) _ _).symm.trans h)

namespace SurgeryPresentation

open GGraph

variable {φ} {P : GGraph X x} (Q : SurgeryPresentation P)

/-- The degrees of the strands for other tracks. -/
theorem signedDegree_gauge (t s : P.TrackSystem) (γ : Q.LinkTracks) :
    ∀ a, signedDegree (Q.degree φ t γ) a =
      shift φ t s _ a * signedDegree (Q.degree φ s γ) a * (shift φ t s _ a)⁻¹
  | (.inl r, true) => degree_gauge t s r
  | (.inl r, false) => (congrArg (·⁻¹) (degree_gauge t s r)).trans (by
      simp [signedDegree, degree, shift, mul_assoc])
  | (.inr i, ε) => by cases ε <;> simp [signedDegree, degree, shift]

variable {Q} (D : Q.Drawing φ) (t : P.TrackSystem) (h : ∀ c, between φ t D.tracks (.inr c) = 1)

/-- The drawing with the tracks `t`. -/
def Drawing.changeTracks : Q.Drawing φ :=
  { D with
    tracks := t
    turn := shiftTurn φ t D.tracks D.turn
    page := D.page.map (Sum.map id (gaugeLabel (shift φ t D.tracks Q.components)))
    page_eq := by
      rw [List.map_map, ← D.page_eq]
      exact congrArg (List.map · _) (funext fun a => by cases a <;> rfl)
    label := gaugeLabel (shift φ t D.tracks Q.components) ∘ D.label
    row_eq := by
      rw [pageLabels_gauge (labels_gauge h D.turn false), D.row_eq, List.map_ofFn]
    wordRow_eq := by
      rw [pageLabels_gauge (labels_gauge h D.turn true), wordRow_gauge (Q.signedDegree_gauge t _ _),
        D.wordRow_eq, List.map_ofFn]
    meridian := fun i => by
      rw [Function.comp_apply, strandDegree_gaugeLabel (Q.signedDegree_gauge t _ _)]
      exact D.meridian i
    track_eq := fun c => by
      obtain ⟨p, hp, he⟩ := D.track_eq c
      exact ⟨p, hp, (image_eq_of_between φ (h c) Q.map).trans he⟩ }

end SurgeryPresentation

/-- The elements of two detours between tracks of an arc. -/
theorem GGraph.elem_trans_symm_mul {P : GGraph X x} {p q r : P.Point} {w : ↥P.graph.supportᶜ}
    (γ : Path.Homotopic.Quotient p.1 w) (δ : Path.Homotopic.Quotient q.1 w)
    (τ : Path.Homotopic.Quotient r.1 w) :
    elem φ (p := p) (q := q) (γ.trans δ.symm) * elem φ (p := q) (q := r) (δ.trans τ.symm) =
      elem φ (p := p) (q := r) (γ.trans τ.symm) := by
  obtain ⟨P, rfl⟩ := P.exists_mappedGraph
  rw [MappedGraph.elem_trans_symm, MappedGraph.elem_trans_symm, MappedGraph.elem_trans_symm,
    quot_mul]

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] (S : BraidedGCrossed k G C)

/-- The comparison of a tensor product with a row of moved labels. -/
theorem rowIso_gauge {ι : Type} {b : ι → G} {V V' : ι → C}
    (e : ∀ a, V' a ≅ (S.action.F (b a)).obj (V a)) :
    ∀ {n : ℕ} {Y : Fin n → C} {a : Fin n → ι} {g g' : Fin n → G}
    (hg : ∀ i, g' i * b (a i) = g i) (f : ∀ i, Y i ≅ (S.action.F (g' i)).obj (V' (a i)))
    (h : List.ofFn (fun i => (g' i, a i)) = (List.ofFn fun i => (g i, a i)).map (gaugeLabel b)),
    rowIso S V' rfl (l := fun i => (g' i, a i)) f ≪≫ gaugeRowIsoOf S e h =
      rowIso S V rfl (l := fun i => (g i, a i)) fun i => f i ≪≫ gaugeIso S (hg i) (e (a i))
  | 0, _, _, _, _, _, _, _ => by
    ext
    exact (Category.id_comp _).trans (Category.id_comp _)
  | n + 1, Y, a, g, g', hg, f, h => by
    obtain rfl : g' = fun i => g i * (b (a i))⁻¹ := funext fun i => eq_mul_inv_of_mul_eq (hg i)
    have hr : List.ofFn (fun i : Fin n => (g i.succ * (b (a i.succ))⁻¹, a i.succ)) =
        (List.ofFn fun i : Fin n => (g i.succ, a i.succ)).map (gaugeLabel b) := by
      rw [List.map_ofFn]
      rfl
    have ih := rowIso_gauge e (fun i => hg i.succ) (fun i => f i.succ) hr
    have hc := gaugeRowIsoOf_cons S e (g 0, a 0) hr (congrArg (_ :: ·) hr)
    have he := (eqToHom_gaugeRowIsoOf S e (List.ofFn_succ
      (f := fun i : Fin (n + 1) => (g i * (b (a i))⁻¹, a i))).symm (List.ofFn_succ
        (f := fun i : Fin (n + 1) => (g i, a i))).symm (congrArg (_ :: ·) hr) h).trans
          (congrArg (· ≫ _) hc)
    ext
    have key : ∀ {A B A' B' A'' B'' R R' : C} (x : A ⟶ A') (y : B ⟶ B') (x' : A' ⟶ A'')
        (y' : B' ⟶ B'') (t : A' ⊗ B' ⟶ R) (u : R ⟶ R') (t' : A'' ⊗ B'' ⟶ R') (z : B ⟶ B''),
        t ≫ u = (x' ⊗ₘ y') ≫ t' → y ≫ y' = z → ((x ⊗ₘ y) ≫ t) ≫ u = ((x ≫ x') ⊗ₘ z) ≫ t' := by
      intro A B A' B' A'' B'' R R' x y x' y' t u t' z h₁ h₂
      rw [Category.assoc, h₁, tensorHom_comp_tensorHom_assoc, h₂]
    exact key _ _ _ _ _ _ _ _ he (congrArg Iso.hom ih)

variable {S}

/-- Composition over the elements of the group. -/
theorem trans_gaugeIso {g c t : G} (h : g * c = t) {X Y Z : C} (f : X ≅ (S.action.F g).obj Y)
    (j : Y ≅ (S.action.F c).obj Z) : f ≪≫ gaugeIso S h j = S.action.compIso h f j := by
  subst h
  ext
  simp [gaugeIso, GroupAction.compIso_rfl]

variable {φ}

/-- The colours of an arc along a track `δ'`, compared with that along `τ` through one along `τ'`
and through one along `δ`. -/
theorem Precolouring.iso_gaugeIso {P : GGraph X x} (u : Precolouring S φ P) {p p' q q' : P.Point}
    {r : Fin P.graph.arcs} {δ' : P.Track p' (.inl r)} {δ : P.Track p (.inl r)}
    {τ' : P.Track q' (.inl r)} {τ : P.Track q (.inl r)} {β : P.Detour p' p} {g g' b : G}
    (hg : g' * b = g) (h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈) :
    u.iso (δ'.trans τ'.symm) τ' δ' h₁ g' h₂ ≪≫
        gaugeIso S hg (u.iso (τ'.trans τ.symm) τ τ' h₃ b h₄) =
      (u.iso β δ δ' h₅ 1 h₆ ≪≫ S.action.unitIso.app _) ≪≫ u.iso (δ.trans τ.symm) τ δ h₇ g h₈ := by
  have hκ : β.trans (δ.trans τ.symm) = δ'.trans τ.symm := by
    rw [← Path.Homotopic.Quotient.trans_assoc, h₅]
  have hκ' : (δ'.trans τ'.symm).trans (τ'.trans τ.symm) = δ'.trans τ.symm := by
    rw [← Path.Homotopic.Quotient.trans_assoc, h₁]
  have hγ : (δ'.trans τ.symm).trans τ = δ' := by
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  rw [trans_gaugeIso, ← S.action.one_compIso (one_mul g),
    u.compIso_iso hg _ _ hγ _ _ (by rw [← hg, ← h₂, ← h₄, GGraph.elem_trans_symm_mul]),
    u.compIso_iso (one_mul g) _ _ hγ]

variable [RightRigidCategory C]

namespace SurgeryPresentation

open GGraph

variable {P : ColouredXGraph S φ} {Q : SurgeryPresentation P.toXGraph} (D : Q.Drawing φ)
  (t : P.TrackSystem) (h : ∀ c, between φ t D.tracks (.inr c) = 1) (V : Fin Q.components → C)

namespace Drawing

/-- The colours in the drawing for other tracks. -/
def colourIso : ∀ a, (D.changeTracks t h).colour V a ≅
    (S.action.F (shift φ t D.tracks _ a)).obj (D.colour V a)
  | (.inl r, _) => signedIso _ (P.colouring.iso ((t (.inl r)).2.trans (D.tracks (.inl r)).2.symm)
      (D.tracks (.inl r)).2 (t (.inl r)).2
      (by rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.trans_refl]) _ rfl) rfl
  | (.inr i, _) => signedIso _ (S.action.unitIso.app (V i)).symm rfl

theorem signedIso_gaugeIso {g c t : G} (h : g * c = t) {X Y Z : C} (f : X ≅ (S.action.F g).obj Y)
    (j : Y ≅ (S.action.F c).obj Z) (ε : Bool) :
    signedIso _ f (rfl : ε = ε) ≪≫ gaugeIso S h (signedIso _ j (rfl : ε = ε)) =
      signedIso _ (f ≪≫ gaugeIso S h j) (rfl : ε = ε) := by
  rw [trans_gaugeIso, trans_gaugeIso]
  exact (signedIso_transIso (S.action.mulIso h) f j rfl rfl rfl).symm

theorem signedIso_unitIso {g : G} {X Y Z : C} (f : X ≅ (S.action.F 1).obj Y)
    (j : Y ≅ (S.action.F g).obj Z) (ε : Bool) :
    signedIso _ f (rfl : ε = ε) ≪≫ S.action.unitIso.app _ ≪≫ signedIso _ j (rfl : ε = ε) =
      signedIso _ ((f ≪≫ S.action.unitIso.app Y) ≪≫ j) (rfl : ε = ε) := by
  rw [← Iso.trans_assoc, ← S.action.one_compIso (one_mul g), ← S.action.one_compIso (one_mul g)]
  exact (signedIso_transIso (S.action.mulIso (one_mul g)) f j rfl rfl rfl).symm

theorem baseIso_changeTracks (top : Bool) (c : Fin P.graph.coupons) (hc) :
    (D.changeTracks t h).baseIso V top c ≪≫
        gaugeRowIsoOf S (D.colourIso t h V) (labels_gauge h D.turn top (.inl (.inl c))) =
      P.colouring.baseIso ((t (.inr c)).2.trans (D.tracks (.inr c)).2.symm) (D.tracks (.inr c)).2
        (t (.inr c)).2 hc 1 (h c) top ≪≫ S.action.unitIso.app _ ≪≫ D.baseIso V top c := by
  refine (rowIso_gauge S (D.colourIso t h V) (fun i => ?_) _ _).trans
    (Eq.trans ?_ (tensorIso_unitIso_rowIso _ rfl _ _).symm)
  · have hl := labels_gauge h D.turn (l := Q.components) top (.inl (.inl c))
    rw [labels, labels, List.map_ofFn] at hl
    exact eq_mul_inv_iff_mul_eq.1 (congrArg Prod.fst (congrFun (List.ofFn_injective hl) i))
  · refine congrArg (rowIso S _ rfl) (funext fun i => ?_)
    refine (signedIso_gaugeIso _ _ _ _).trans (Eq.trans ?_ (signedIso_unitIso _ _ _).symm)
    exact congrArg (signedIso _ · rfl) (P.colouring.iso_gaugeIso _ _ _ _ _ _ _ _ _)

omit [RightRigidCategory C] in
theorem gaugeRowIsoOf_nil {ι : Type} {b : ι → G} {V V' : ι → C}
    (e : ∀ a, V' a ≅ (S.action.F (b a)).obj (V a)) (h) :
    (gaugeRowIsoOf S e (r := []) (r' := []) h).hom = 𝟙 (𝟙_ C) :=
  Category.id_comp _

omit [RightRigidCategory C] in
/-- The comparison of the labels at a turn. -/
theorem gaugeRowIsoOf_pair {ι : Type} {b : ι → G} {V V' : ι → C}
    (e : ∀ a, V' a ≅ (S.action.F (b a)).obj (V a)) {i j : ι} {g g' l l' : G} (hg : g' * b i = g)
    (hl : l' * b j = l) (h : [(g', i), (l', j)] = [(g, i), (l, j)].map (gaugeLabel b)) :
    (gaugeRowIsoOf S e h).hom =
      ((gaugeIso S hg (e i)).hom ⊗ₘ (gaugeIso S hl (e j)).hom ⊗ₘ 𝟙 (𝟙_ C)) := by
  obtain rfl := eq_mul_inv_of_mul_eq hg
  obtain rfl := eq_mul_inv_of_mul_eq hl
  exact Category.id_comp _

variable [PivotalCategoryB C]

/-- The colours of the boxes for other tracks. -/
theorem boxHom_changeTracks (hS : S.IsGRibbon) : ∀ c : P.Box Q.components,
    (D.changeTracks t h).boxHom V c ≫
        (gaugeRowIsoOf S (D.colourIso t h V) (labels_gauge h D.turn true c)).hom =
      (gaugeRowIsoOf S (D.colourIso t h V) (labels_gauge h D.turn false c)).hom ≫ D.boxHom V c
  | .inl (.inl c) => by
    have hc : ((t (.inr c)).2.trans (D.tracks (.inr c)).2.symm).trans (D.tracks (.inr c)).2 =
        (t (.inr c)).2 := by
      rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.trans_refl]
    have key : ∀ {A A' B B' D D' E E' : C} (F : C ⥤ C) (w : F ≅ 𝟭 C) (i' : A' ≅ D') (j' : B' ≅ E')
        (i : A ≅ D) (j : B ≅ E) (f' : A' ⟶ B') (f : A ⟶ B) (a : A' ⟶ F.obj A) (b : B' ⟶ F.obj B)
        (d : D' ⟶ D) (e : E' ⟶ E), i'.hom ≫ d = a ≫ w.hom.app A ≫ i.hom →
        j'.hom ≫ e = b ≫ w.hom.app B ≫ j.hom → f' ≫ b = a ≫ F.map f →
        (i'.inv ≫ f' ≫ j'.hom) ≫ e = d ≫ i.inv ≫ f ≫ j.hom := by
      intro A A' B B' D D' E E' F w i' j' i j f' f a b d e h₀ h₁ h₂
      simp only [Category.assoc]
      rw [h₁, reassoc_of% h₂, w.hom.naturality_assoc, Iso.inv_comp_eq, reassoc_of% h₀,
        Iso.hom_inv_id_assoc]
      rfl
    exact key _ S.action.unitIso _ _ _ _ _ _ _ _ _ _
      (congrArg Iso.hom (D.baseIso_changeTracks t h V false c hc))
      (congrArg Iso.hom (D.baseIso_changeTracks t h V true c hc))
      (P.colouring.hom_natural _ (D.tracks (.inr c)).2 (t (.inr c)).2 hc 1 (h c))
  | .inl (.inr ⟨(r, false), ha⟩) => by
    have h₀ := gaugeRowIsoOf_nil (D.colourIso t h V)
      (labels_gauge h D.turn false (.inl (.inr ⟨(r, false), ha⟩)))
    let a := D.turn ⟨(r, false), ha⟩
    have h₁ := gaugeRowIsoOf_pair (D.colourIso t h V) (i := (.inl r, a.2)) (j := (.inl r, !a.2))
      (g := a.1) (l := a.1) (inv_mul_cancel_right _ _) (inv_mul_cancel_right _ _)
      (labels_gauge h D.turn true (.inl (.inr ⟨(r, false), ha⟩)))
    refine Eq.trans ?_ ((congrArg (· ≫ D.boxHom V (.inl (.inr ⟨(r, false), ha⟩))) h₀).trans
      (Category.id_comp _)).symm
    exact (congrArg ((D.changeTracks t h).boxHom V (.inl (.inr ⟨(r, false), ha⟩)) ≫ ·) h₁).trans
      (lowerTurn_gauge S (hS.isPivotalFunctor _) _ _ _)
  | .inl (.inr ⟨(r, true), ha⟩) => by
    have h₀ := gaugeRowIsoOf_nil (D.colourIso t h V)
      (labels_gauge h D.turn true (.inl (.inr ⟨(r, true), ha⟩)))
    let a := D.turn ⟨(r, true), ha⟩
    have h₁ := gaugeRowIsoOf_pair (D.colourIso t h V) (i := (.inl r, a.2)) (j := (.inl r, !a.2))
      (g := a.1) (l := a.1) (inv_mul_cancel_right _ _) (inv_mul_cancel_right _ _)
      (labels_gauge h D.turn false (.inl (.inr ⟨(r, true), ha⟩)))
    refine ((congrArg ((D.changeTracks t h).boxHom V (.inl (.inr ⟨(r, true), ha⟩)) ≫ ·) h₀).trans
      (Category.comp_id _)).trans ?_
    exact (upperTurn_gauge S (hS.isPivotalFunctor _) _ _ _).trans
      (congrArg (· ≫ D.boxHom V (.inl (.inr ⟨(r, true), ha⟩))) h₁).symm
  | .inr _ => (Category.id_comp _).trans (Category.comp_id _).symm

/-- **The value of the coloured graph in space does not depend on the tracks.** -/
theorem graphValue_changeTracks (hS : S.IsGRibbon) (hV) :
    Q.graphValue (D.changeTracks t h) V hS hV = Q.graphValue D V hS hV :=
  leftTrace_couponBraidHom_gauge (D.colourIso t h _) (Q.signedDegree_gauge t _ _) _ _
    (labels_gauge h D.turn false) (labels_gauge h D.turn true) _ _ (D.boxHom_changeTracks t h _ hS)
    _ _ _ _ _ _ _ _

/-- **The value of a surgery presentation does not depend on the tracks.** -/
theorem value_changeTracks (hS : IsAnomalyFree S) {n : G → ℕ} {J : ∀ a, Fin (n a) → C}
    (hJ : S.grading.IsRepresentativeSet k n J) :
    Q.value (D.changeTracks t h) hS hJ = Q.value D hS hJ :=
  congrArg (_ * ·) (Finset.sum_congr rfl fun _ _ =>
    congrArg (_ * endScalar k ·) (D.graphValue_changeTracks t h _ _ _))

end Drawing

end SurgeryPresentation

end FurtherTheory.GraphHQFT
