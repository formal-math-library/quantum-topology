/-
The tensor product over an A∞ category for every interval.
-/
import Canon.Lemmas.FurtherNotions.CutDiagram.Functoriality
import Canon.Lemmas.FurtherProofs.BlobGluing.IntervalMaps

/-!
# The tensor product for every interval

The tensor product of two modules over a disk-like A∞ `1`-category can be formed with any interval
in place of the unit interval, and homeomorphisms of intervals act.

## Main definitions

* `FurtherNotions.AInfinityTensorProduct.onIntervals M N`: the functor on the intervals.
-/

open CategoryTheory Limits MonoidalCategory Set
open PLBlob PLBlob.CutDiagram FurtherNotions.CutDiagram FurtherNotions.HomotopyColimit

universe w

noncomputable section

namespace FurtherNotions.AInfinityTensorProduct

section Restriction

variable {J J' : OneBall} (φ : J ⟶ J')

theorem exists_restriction {s t : J.carrier} (h : (s : ℝ) < t) {s' t' : ℝ} (h' : s' < t')
    (hs : (φ.1 s : ℝ) = s') (ht : (φ.1 t : ℝ) = t') :
    ∃ g : OneBall.mk h ⟶ .mk h', OneBall.Restricts φ g := by
  obtain ⟨K, g, h1, h2, hg⟩ := OneBall.exists_restricts (K := .mk h) φ (Icc_subset_Icc s.2.1 t.2.2)
  obtain rfl : K = .mk h' := Subtype.ext (NonemptyInterval.ext
    (Prod.ext (h1.trans hs) (h2.trans ht)))
  exact ⟨g, hg⟩

/-- The restriction of a homeomorphism to a part of an interval. -/
def restriction {s t : J.carrier} (h : (s : ℝ) < t) {s' t' : ℝ} (h' : s' < t')
    (hs : (φ.1 s : ℝ) = s') (ht : (φ.1 t : ℝ) = t') : OneBall.mk h ⟶ .mk h' :=
  (exists_restriction φ h h' hs ht).choose

theorem restricts_restriction {s t : J.carrier} (h : (s : ℝ) < t) {s' t' : ℝ} (h' : s' < t')
    (hs : (φ.1 s : ℝ) = s') (ht : (φ.1 t : ℝ) = t') :
    OneBall.Restricts φ (restriction φ h h' hs ht) :=
  (exists_restriction φ h h' hs ht).choose_spec

/-- The restriction to a part is unique. -/
theorem eq_restriction {s t : J.carrier} (h : (s : ℝ) < t) {s' t' : ℝ} (h' : s' < t')
    (hs : (φ.1 s : ℝ) = s') (ht : (φ.1 t : ℝ) = t') {g : OneBall.mk h ⟶ .mk h'}
    (hg : OneBall.Restricts φ g) : g = restriction φ h h' hs ht :=
  OneBall.hom_ext fun x => Subtype.ext <|
    (hg x ⟨x, s.2.1.trans x.2.1, x.2.2.trans t.2.2⟩ rfl).trans
      (restricts_restriction φ h h' hs ht x _ rfl).symm

theorem restriction_id {s t : J.carrier} (h : (s : ℝ) < t) :
    restriction (𝟙 J) h h rfl rfl = 𝟙 _ :=
  (eq_restriction (𝟙 J) h h rfl rfl fun _ _ e => e).symm

theorem restriction_comp {J'' : OneBall} (ψ : J' ⟶ J'') {s t : J.carrier} (h : (s : ℝ) < t)
    {s' t' : J'.carrier} (h' : (s' : ℝ) < t') {s'' t'' : ℝ} (h'' : s'' < t'') (hs : φ.1 s = s')
    (ht : φ.1 t = t') (hs' : (ψ.1 s' : ℝ) = s'') (ht' : (ψ.1 t' : ℝ) = t'') :
    restriction (φ ≫ ψ) h h'' ((congrArg (fun x => (ψ.1 x : ℝ)) hs).trans hs')
        ((congrArg (fun x => (ψ.1 x : ℝ)) ht).trans ht') =
      restriction φ h h' (congrArg Subtype.val hs) (congrArg Subtype.val ht) ≫
        restriction ψ h' h'' hs' ht' :=
  (eq_restriction (φ ≫ ψ) h h'' _ _ fun x y e => restricts_restriction ψ h' h'' hs' ht' _ _
    (restricts_restriction φ h h' _ _ x y e)).symm

end Restriction

section Functor

variable {K : Type w} [CommRing K] {Obj : Type}
  {hom : Obj → Obj → OneBall ⥤ ChainComplex (ModuleCat.{w} K) ℕ} {A : AInfinityCategory hom}
  {right left : Obj → OneBall ⥤ ChainComplex (ModuleCat.{w} K) ℕ} (M : A.RightModule right)
  (N : A.LeftModule left)

/-- The diagram on the permissible decompositions of an interval. -/
def intervalDiagram (J : OneBall) :
    {x : Finset (Ioo J.1.fst J.1.snd) // x.Nonempty}ᵒᵈ ⥤ ChainComplex (ModuleCat.{w} K) ℕ :=
  diagram (C := Ioo J.1.fst J.1.snd) (Obj := Obj)
    (H := fun u v h => (hom u.2 v.2).obj (.mk (Subtype.coe_lt_coe.2 h)))
    (E := fun u => (left u.2).obj (.mk u.1.2.2)) (S := fun u => (right u.2).obj (.mk u.1.2.1))
    (fun u v w h h' => A.comp u.2 v.2 w.2 h h') (fun u v h => N.act u.2 v.2 h v.1.2.2)
    (fun u v h => M.act u.2 v.2 u.1.2.1 h)
    (fun u v w x h h' h'' => A.comp_assoc u.2 v.2 w.2 x.2 h h' h'')
    (fun u v w h h' => N.act_assoc u.2 v.2 w.2 h h' w.1.2.2)
    (fun u v w h h' => M.act_assoc u.2 v.2 w.2 u.1.2.1 h h')

variable {J J' J'' : OneBall} (φ : J ⟶ J') (ψ : J' ⟶ J'')

/-- A cut as a point of the interval. -/
abbrev point (t : Ioo J.1.fst J.1.snd) : J.carrier := ⟨t, Ioo_subset_Icc_self t.2⟩

/-- The images of the cuts under a homeomorphism. -/
def moveCut : Ioo J.1.fst J.1.snd ↪o Ioo J'.1.fst J'.1.snd :=
  have hφ : StrictMono φ.1 := φ.2.strictMono_of_injective (EquivLike.injective φ.1)
  OrderEmbedding.ofStrictMono (fun t => ⟨φ.1 (point t),
    (congrArg Subtype.val (OneBall.map_first φ)).symm.trans_lt
      (hφ (show J.first < point t from t.2.1)),
    (Subtype.coe_lt_coe.2 (hφ (show point t < J.last from t.2.2))).trans_eq
      (congrArg Subtype.val (OneBall.map_last φ))⟩) fun _ _ h => hφ h

/-- Gluing commutes with the restrictions of a homeomorphism. -/
theorem glue_restriction {D : Type*} [Category* D] [MonoidalCategory D] {F G H : OneBall ⥤ D}
    (m : GluingMap F G H) (hm : m.IsNatural) {r s t : J.carrier} (h : (r : ℝ) < s)
    (h' : (s : ℝ) < t) {r' s' t' : ℝ} (k : r' < s') (k' : s' < t') (hr : (φ.1 r : ℝ) = r')
    (hs : (φ.1 s : ℝ) = s') (ht : (φ.1 t : ℝ) = t') :
    m h h' ≫ H.map (restriction φ (h.trans h') (k.trans k') hr ht) =
      (F.map (restriction φ h k hr hs) ⊗ₘ G.map (restriction φ h' k' hs ht)) ≫ m k k' :=
  hm h h' k k' _ _ _
    (fun x y e => (restricts_restriction φ h k hr hs x ⟨x, r.2.1.trans x.2.1, x.2.2.trans s.2.2⟩
      rfl).trans (restricts_restriction φ (h.trans h') (k.trans k') hr ht y _ e.symm).symm)
    (fun x y e => (restricts_restriction φ h' k' hs ht x ⟨x, s.2.1.trans x.2.1, x.2.2.trans t.2.2⟩
      rfl).trans (restricts_restriction φ (h.trans h') (k.trans k') hr ht y _ e.symm).symm)

variable (hom) in
/-- A homeomorphism acts on the values on the pieces between two cuts. -/
def moveMid (u v : Ioo J.1.fst J.1.snd × Obj) (h : u.1 < v.1) :
    (hom u.2 v.2).obj (.mk (Subtype.coe_lt_coe.2 h)) ⟶
      (hom u.2 v.2).obj (.mk (Subtype.coe_lt_coe.2 ((moveCut φ).lt_iff_lt.2 h))) :=
  (hom u.2 v.2).map (restriction φ (s := point u.1) (t := point v.1) _ _ rfl rfl)

variable (left) in
/-- A homeomorphism acts on the values on the last pieces. -/
def moveUp (u : Ioo J.1.fst J.1.snd × Obj) :
    (left u.2).obj (.mk u.1.2.2) ⟶ (left u.2).obj (.mk (moveCut φ u.1).2.2) :=
  (left u.2).map (restriction φ (s := point u.1) (t := J.last) _ _ rfl
    (congrArg Subtype.val (OneBall.map_last φ)))

variable (right) in
/-- A homeomorphism acts on the values on the first pieces. -/
def moveLow (u : Ioo J.1.fst J.1.snd × Obj) :
    (right u.2).obj (.mk u.1.2.1) ⟶ (right u.2).obj (.mk (moveCut φ u.1).2.1) :=
  (right u.2).map (restriction φ (s := J.first) (t := point u.1) _ _
    (congrArg Subtype.val (OneBall.map_first φ)) rfl)

theorem moveCut_lt {s t : Ioo J.1.fst J.1.snd} (h : s < t) :
    (moveCut φ s : ℝ) < moveCut φ t :=
  (moveCut φ).lt_iff_lt.2 h

theorem comp_moveMid (u v w : Ioo J.1.fst J.1.snd × Obj) (h : u.1 < v.1) (h' : v.1 < w.1) :
    A.comp u.2 v.2 w.2 (Subtype.coe_lt_coe.2 h) (Subtype.coe_lt_coe.2 h') ≫
        moveMid hom φ u w (h.trans h') =
      (moveMid hom φ u v h ⊗ₘ moveMid hom φ v w h') ≫
        A.comp u.2 v.2 w.2 (moveCut_lt φ h) (moveCut_lt φ h') :=
  glue_restriction φ (A.comp u.2 v.2 w.2) (A.comp_natural u.2 v.2 w.2) (r := point u.1)
    (s := point v.1) (t := point w.1) h h' (moveCut_lt φ h) (moveCut_lt φ h') rfl rfl rfl

theorem act_moveUp (u v : Ioo J.1.fst J.1.snd × Obj) (h : u.1 < v.1) :
    N.act u.2 v.2 (Subtype.coe_lt_coe.2 h) v.1.2.2 ≫ moveUp left φ u =
      (moveMid hom φ u v h ⊗ₘ moveUp left φ v) ≫
        N.act u.2 v.2 (moveCut_lt φ h) (moveCut φ v.1).2.2 :=
  glue_restriction φ (N.act u.2 v.2) (N.act_natural u.2 v.2) (r := point u.1) (s := point v.1)
    (t := J.last) h v.1.2.2 (moveCut_lt φ h) (moveCut φ v.1).2.2 rfl rfl
    (congrArg Subtype.val (OneBall.map_last φ))

theorem act_moveLow (u v : Ioo J.1.fst J.1.snd × Obj) (h : u.1 < v.1) :
    M.act u.2 v.2 u.1.2.1 (Subtype.coe_lt_coe.2 h) ≫ moveLow right φ v =
      (moveLow right φ u ⊗ₘ moveMid hom φ u v h) ≫
        M.act u.2 v.2 (moveCut φ u.1).2.1 (moveCut_lt φ h) :=
  glue_restriction φ (M.act u.2 v.2) (M.act_natural u.2 v.2) (r := J.first) (s := point u.1)
    (t := point v.1) u.1.2.1 h (moveCut φ u.1).2.1 (moveCut_lt φ h)
    (congrArg Subtype.val (OneBall.map_first φ)) rfl rfl

/-- A homeomorphism acts on the diagrams on the permissible decompositions. -/
def intervalMap : intervalDiagram M N J ⟶
    (cutsMove (moveCut φ)).monotone.functor ⋙ intervalDiagram M N J' :=
  diagramMove (moveCut φ) _ _ _ _ _ _ (moveMid hom φ) (moveUp left φ) (moveLow right φ)
    (comp_moveMid φ) (act_moveUp N φ) (act_moveLow M φ) _ _ _ _ _ _

theorem moveMid_id (u v : Ioo J.1.fst J.1.snd × Obj) (h : u.1 < v.1) :
    moveMid hom (𝟙 J) u v h = 𝟙 _ :=
  (congrArg (hom u.2 v.2).map (restriction_id (s := point u.1) (t := point v.1) h)).trans
    ((hom u.2 v.2).map_id _)

theorem moveUp_id (u : Ioo J.1.fst J.1.snd × Obj) : moveUp left (𝟙 J) u = 𝟙 _ :=
  (congrArg (left u.2).map (restriction_id (s := point u.1) (t := J.last) u.1.2.2)).trans
    ((left u.2).map_id _)

theorem moveLow_id (u : Ioo J.1.fst J.1.snd × Obj) : moveLow right (𝟙 J) u = 𝟙 _ :=
  (congrArg (right u.2).map (restriction_id (s := J.first) (t := point u.1) u.1.2.1)).trans
    ((right u.2).map_id _)

theorem moveMid_comp (u v : Ioo J.1.fst J.1.snd × Obj) (h : u.1 < v.1) :
    moveMid hom (φ ≫ ψ) u v h = moveMid hom φ u v h ≫
      moveMid hom ψ (move (moveCut φ) u) (move (moveCut φ) v) ((moveCut φ).lt_iff_lt.2 h) :=
  (congrArg (hom u.2 v.2).map (restriction_comp φ ψ (s := point u.1) (t := point v.1) h
    (s' := point (moveCut φ u.1)) (t' := point (moveCut φ v.1)) (moveCut_lt φ h)
      (moveCut_lt (φ ≫ ψ) h) rfl rfl rfl rfl)).trans ((hom u.2 v.2).map_comp _ _)

theorem moveUp_comp (u : Ioo J.1.fst J.1.snd × Obj) :
    moveUp left (φ ≫ ψ) u = moveUp left φ u ≫ moveUp left ψ (move (moveCut φ) u) :=
  (congrArg (left u.2).map (restriction_comp φ ψ (s := point u.1) (t := J.last) u.1.2.2
    (s' := point (moveCut φ u.1)) (t' := J'.last) (moveCut φ u.1).2.2
      (moveCut (φ ≫ ψ) u.1).2.2 rfl (OneBall.map_last φ) rfl
        (congrArg Subtype.val (OneBall.map_last ψ)))).trans ((left u.2).map_comp _ _)

theorem moveLow_comp (u : Ioo J.1.fst J.1.snd × Obj) :
    moveLow right (φ ≫ ψ) u = moveLow right φ u ≫ moveLow right ψ (move (moveCut φ) u) :=
  (congrArg (right u.2).map (restriction_comp φ ψ (s := J.first) (t := point u.1) u.1.2.1
    (s' := J'.first) (t' := point (moveCut φ u.1)) (moveCut φ u.1).2.1
      (moveCut (φ ≫ ψ) u.1).2.1 (OneBall.map_first φ) rfl
        (congrArg Subtype.val (OneBall.map_first ψ)) rfl)).trans ((right u.2).map_comp _ _)

variable (hom right left) in
/-- The tensor products over the pieces of labelled cuts of an interval, summed over the labels. -/
abbrev piecesSum (J : OneBall) (x : Finset (Ioo J.1.fst J.1.snd)) :
    ChainComplex (ModuleCat.{w} K) ℕ :=
  ∐ summand (C := Ioo J.1.fst J.1.snd) (Obj := Obj)
    (fun u v h => (hom u.2 v.2).obj (.mk (Subtype.coe_lt_coe.2 h)))
    (fun u => (left u.2).obj (.mk u.1.2.2)) (fun u => (right u.2).obj (.mk u.1.2.1)) x

variable (hom right left) in
/-- A homeomorphism acts on the sums over the labels. -/
abbrev piecesMap (x : Finset (Ioo J.1.fst J.1.snd)) : piecesSum hom right left J x ⟶
    piecesSum hom right left J' (x.map (moveCut φ).toEmbedding) :=
  sumMove (moveCut φ) (moveMid hom φ) (moveUp left φ) (moveLow right φ) x

theorem piecesMap_id (x : Finset (Ioo J.1.fst J.1.snd)) :
    piecesMap hom right left (𝟙 J) x ≫
      eqToHom (congrArg (piecesSum hom right left J) Finset.map_refl) = 𝟙 _ :=
  (congrArg (· ≫ _) (sumMove_congr moveMid_id moveUp_id moveLow_id x)).trans
    (sumMove_refl (C := Ioo J.1.fst J.1.snd) (Obj := Obj)
      (H := fun u v h => (hom u.2 v.2).obj (.mk (Subtype.coe_lt_coe.2 h)))
      (E := fun u => (left u.2).obj (.mk u.1.2.2)) (S := fun u => (right u.2).obj (.mk u.1.2.1)) x)

theorem piecesMap_comp (x : Finset (Ioo J.1.fst J.1.snd)) :
    piecesMap hom right left (φ ≫ ψ) x ≫
        eqToHom (congrArg (piecesSum hom right left J'')
          (Finset.map_map (moveCut φ).toEmbedding (moveCut ψ).toEmbedding x).symm) =
      piecesMap hom right left φ x ≫ piecesMap hom right left ψ _ :=
  (congrArg (· ≫ _) (sumMove_congr (moveMid_comp φ ψ) (moveUp_comp φ ψ) (moveLow_comp φ ψ) x)).trans
    (sumMove_trans (C := Ioo J.1.fst J.1.snd) (C' := Ioo J'.1.fst J'.1.snd)
      (C'' := Ioo J''.1.fst J''.1.snd) (Obj := Obj)
      (H := fun u v h => (hom u.2 v.2).obj (.mk (Subtype.coe_lt_coe.2 h)))
      (E := fun u => (left u.2).obj (.mk u.1.2.2)) (S := fun u => (right u.2).obj (.mk u.1.2.1))
      (H' := fun u v h => (hom u.2 v.2).obj (.mk (Subtype.coe_lt_coe.2 h)))
      (E' := fun u => (left u.2).obj (.mk u.1.2.2)) (S' := fun u => (right u.2).obj (.mk u.1.2.1))
      (H'' := fun u v h => (hom u.2 v.2).obj (.mk (Subtype.coe_lt_coe.2 h)))
      (E'' := fun u => (left u.2).obj (.mk u.1.2.2))
      (S'' := fun u => (right u.2).obj (.mk u.1.2.1)) (moveCut φ) (moveCut ψ) (moveMid hom φ)
      (moveUp left φ) (moveLow right φ) (moveMid hom ψ) (moveUp left ψ) (moveLow right ψ) x)

open ChainFactorization in
/-- The **tensor product for every interval** in place of the unit interval. -/
def onIntervals : OneBall ⥤ ChainComplex (ModuleCat.{w} K) ℕ where
  obj J := hocolim (intervalDiagram M N J)
  map φ := hocolimMap (cutsMove (moveCut φ)) (intervalMap M N φ)
  map_id J :=
    let α : intervalDiagram M N J ⟶
        (OrderHom.id : _ →o _).monotone.functor ⋙ intervalDiagram M N J :=
      { app _ := 𝟙 _
        naturality _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm }
    (hocolimMap_congr cutsMove_refl (α' := α) fun _ => piecesMap_id _).trans
      (hocolimMap_id α fun _ => rfl)
  map_comp {J _ J''} φ ψ :=
    let γ : intervalDiagram M N J ⟶ ((cutsMove (moveCut ψ)).comp
        (cutsMove (moveCut φ))).monotone.functor ⋙ intervalDiagram M N J'' :=
      intervalMap M N φ ≫ Functor.whiskerLeft (cutsMove (moveCut φ)).monotone.functor
        (intervalMap M N ψ)
    (hocolimMap_congr (cutsMove_trans (moveCut φ) (moveCut ψ)) (α' := γ)
      fun _ => piecesMap_comp φ ψ _).trans (hocolimMap_comp _ _ _ _ γ fun _ => rfl)

open ChainFactorization in
/-- The inclusion of the pieces of labelled cuts. -/
def piecesIncl {x : Finset (Ioo J.1.fst J.1.snd)} (hx : x.Nonempty) {β : x → Obj}
    {l : List (Ioo J.1.fst J.1.snd × Obj)} (hl : labelled x β = l) (h : l.Pairwise (·.1 < ·.1)) :
    pieces (C := Ioo J.1.fst J.1.snd) (Obj := Obj)
      (fun u v h => (hom u.2 v.2).obj (.mk (Subtype.coe_lt_coe.2 h)))
      (fun u => (left u.2).obj (.mk u.1.2.2)) (fun u => (right u.2).obj (.mk u.1.2.1)) l h ⟶
        (onIntervals M N).obj J :=
  incl _ _ _ hl h ≫ hocolim.vertex (intervalDiagram M N J) (.toDual ⟨x, hx⟩)

theorem piecesIncl_congr {x x' : Finset (Ioo J.1.fst J.1.snd)} (e : x = x') (hx : x.Nonempty)
    (hx' : x'.Nonempty) {β : x → Obj} {β' : x' → Obj} {l : List (Ioo J.1.fst J.1.snd × Obj)}
    (hl : labelled x β = l) (hl' : labelled x' β' = l) (h : l.Pairwise (·.1 < ·.1)) :
    piecesIncl M N hx hl h = piecesIncl M N hx' hl' h := by
  subst e
  obtain rfl := labelled_injective (hl.trans hl'.symm)
  rfl

theorem piecesIncl_map {x : Finset (Ioo J.1.fst J.1.snd)} (hx : x.Nonempty) {β : x → Obj}
    {l : List (Ioo J.1.fst J.1.snd × Obj)} (hl : labelled x β = l) (h : l.Pairwise (·.1 < ·.1)) :
    piecesIncl M N hx hl h ≫ (onIntervals M N).map φ =
      piecesMove (moveCut φ) (moveMid hom φ) (moveUp left φ) (moveLow right φ) l h ≫
        piecesIncl M N hx.map ((labelled_move (moveCut φ) β).trans (congrArg _ hl))
          (pairwise_move (moveCut φ) h) := by
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (vertex_hocolimMap _ _ _)).trans ?_)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (incl_sumMove _ _ _ _ hl h)).trans ?_)
  exact Category.assoc _ _ _

/-- The values on the two sides of a labelled cut map to the tensor product. -/
def sidesAt (u : Ioo J.1.fst J.1.snd × Obj) :
    (right u.2).obj (.mk u.1.2.1) ⊗ (left u.2).obj (.mk u.1.2.2) ⟶ (onIntervals M N).obj J :=
  piecesIncl M N (Finset.singleton_nonempty u.1) (labelled_singleton u.1 fun _ => u.2)
    (List.pairwise_singleton _ _)

theorem sidesAt_map (u : Ioo J.1.fst J.1.snd × Obj) {t : Ioo J'.1.fst J'.1.snd}
    (ht : moveCut φ u.1 = t) {f : OneBall.mk u.1.2.1 ⟶ .mk t.2.1}
    {g : OneBall.mk u.1.2.2 ⟶ .mk t.2.2} (hf : OneBall.Restricts φ f)
    (hg : OneBall.Restricts φ g) :
    sidesAt M N u ≫ (onIntervals M N).map φ =
      ((right u.2).map f ⊗ₘ (left u.2).map g) ≫ sidesAt M N (t, u.2) := by
  subst ht
  rw [eq_restriction φ (s := J.first) (t := point u.1) u.1.2.1 (moveCut φ u.1).2.1
    (congrArg Subtype.val (OneBall.map_first φ)) rfl hf, eq_restriction φ (s := point u.1)
      (t := J.last) u.1.2.2 (moveCut φ u.1).2.2 rfl (congrArg Subtype.val (OneBall.map_last φ)) hg]
  exact (piecesIncl_map M N φ _ _ _).trans (congrArg (_ ≫ ·)
    (piecesIncl_congr M N (Finset.map_singleton _ _) _ _ _ _ _))

/-- The values on the two sides of a point map to the tensor product. -/
def sides (x : Obj) : GluingMap (right x) (left x) (onIntervals M N) := fun _ t _ h h' =>
  sidesAt M N (J := .mk (h.trans h')) (⟨t, h, h'⟩, x)

theorem sides_natural (x : Obj) : GluingMap.IsNatural (sides M N x) := by
  intro a b c a' b' c' hab hbc hab' hbc' f g k hf hg
  refine sidesAt_map M N k (⟨b, hab, hbc⟩, x) (t := ⟨b', hab', hbc'⟩) (Subtype.ext ?_) hf hg
  exact (hf ⟨b, right_mem_Icc.2 hab.le⟩ ⟨b, hab.le, hbc.le⟩ rfl).symm.trans
    (congrArg Subtype.val (OneBall.map_last f))

end Functor

end FurtherNotions.AInfinityTensorProduct

end
