/-
The families at the vertices of the nets of selected plaquette curves.
-/
import Canon.Lemmas.LatticeConjectures.Modular.HexagonWord
import Canon.Lemmas.LatticeConjectures.Modular.MirrorFamily
import Canon.Lemmas.LatticeConjectures.Modular.Planar
import Canon.Lemmas.LatticeConjectures.Modular.SheetedWord
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.Network

/-!
# The nets of selected curves

For labels of the plaquettes and a selection of them, the strings on an edge are the points of
the selected curves in the middle of the edge, read along it, in the two sheets.  At a root the
chords between these points and those on the corners are the cups of an open vertex: the root
side is capped with the bundle of the root edge and each corner with its other sheet.  At a
fusion vertex the points are seen from across their sides, which reverses their directions, and
the family is the mirror of the open vertex.

## Main definitions

* `LatticeConjectures.Modular.netBundle`: the strings on an edge.
* `LatticeConjectures.Modular.netFamily`: the open vertex of a root.
* `LatticeConjectures.Modular.netOperator`: the operator of the selected curves.

## Main results

* `LatticeConjectures.Modular.vertexWord_eq`: the word of a vertex is the word of its hexagon.
* `LatticeConjectures.Modular.isCups_vertexCups`: its morphism is the cups of the chords.
-/

open CategoryTheory MonoidalCategory FusionTheory CombinatorialMapB Functor.LaxMonoidal
  Functor.OplaxMonoidal

universe u

namespace LatticeConjectures.Modular

section Word

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} {α : Type*}
  {pt : α → M × Bool} {σ : α → α} (hσ : ∀ a, pt (σ a) = opposite (pt a))

/-- The cap of two opposite points, the given one on the left. -/
noncomputable def capAt (a : α) : pointObj T (pt a) ⊗ pointObj T (pt (σ a)) ⟶ 𝟙_ T.Obj :=
  adjointHom (cupAt hσ a)

/-- A word is capped against its partners in the opposite order, which stand in front of `acc`. -/
noncomputable def nestedCap : ∀ w acc : List α,
    pointsObj T pt w ⊗ pointsObj T pt ((w.map σ).reverseAux acc) ⟶ pointsObj T pt acc
  | [], _ => (λ_ _).hom
  | a :: w, acc => (α_ _ _ _).hom ≫ pointObj T (pt a) ◁ nestedCap w (σ a :: acc) ≫
      (α_ _ _ _).inv ≫ capAt hσ a ▷ _ ≫ (λ_ _).hom

/-- The fold of a curve over a rim, the point of the bottom sheet on the left: the cap, with the
twist where the curve leaves the bottom sheet. The twist makes up for the crossing by which the
sheets are drawn side by side, so that a curve round an edge has the value of its label. -/
noncomputable def foldCap (B : T.Braiding) (a : α) :
    pointObj T (pt a) ⊗ pointObj T (pt (σ a)) ⟶ 𝟙_ T.Obj :=
  (bif (pt a).2 then T.topologicalSpin B (pt a).1 else 1) • capAt hσ a

/-- The word `w` in one sheet beside the same word in the other sheet, folded pairwise. -/
noncomputable def rimCap (B : T.Braiding) : ∀ w : List α,
    letI := B.braidedCategory
    (tensor T.Obj).obj (pointsObj T pt w, pointsObj T pt (w.map σ)) ⟶ 𝟙_ T.Obj
  | [] => (λ_ (𝟙_ T.Obj)).hom
  | a :: w =>
    letI := B.braidedCategory
    pairCap (k' := (pointObj T (pt a), pointObj T (pt (σ a))))
      (k := (pointsObj T pt w, pointsObj T pt (w.map σ))) (foldCap hσ B a) (rimCap B w)

/-- The bundle of two words, one in each sheet, capped against its nested partners. -/
noncomputable def bundleCap (B : T.Braiding) (w : Bool → List α) :
    letI := B.braidedCategory
    (tensor T.Obj).obj (pointsObj T pt (w false), pointsObj T pt (w true)) ⊗
      (tensor T.Obj).obj (pointsObj T pt ((w false).map σ).reverse,
        pointsObj T pt ((w true).map σ).reverse) ⟶ 𝟙_ T.Obj :=
  letI := B.braidedCategory
  μ (tensor T.Obj) _ _ ≫
    (tensor T.Obj).map (Y := 𝟙_ (T.Obj × T.Obj))
      (nestedCap hσ (w false) [], nestedCap hσ (w true) []) ≫ η (tensor T.Obj)

open Classical in
/-- The cups of the noncrossing matching of a word by `σ`, zero if there is none. -/
noncomputable def wordCups (l : List α) : 𝟙_ T.Obj ⟶ pointsObj T pt l :=
  if h : ∃ f, IsCups (obj := fun a => pointObj T (pt a)) σ (cupAt hσ) l f then h.choose else 0

/-- Where there are cups, the cups of a word are its cups. -/
theorem isCups_wordCups {l : List α}
    (h : ∃ f, IsCups (obj := fun a => pointObj T (pt a)) σ (cupAt hσ) l f) :
    IsCups (obj := fun a => pointObj T (pt a)) σ (cupAt hσ) l (wordCups hσ l) := by
  classical
  rw [wordCups, dif_pos h]
  exact h.choose_spec

/-- A word of six parts read as the product of the parts. -/
def sixSplit {C : Type*} [Category C] [MonoidalCategory C] (obj : α → C)
    (l₁ l₂ l₃ l₄ l₅ l₆ : List α) :
    wordObj obj (l₁ ++ (l₂ ++ (l₃ ++ (l₄ ++ (l₅ ++ l₆))))) ⟶
      wordObj obj l₁ ⊗ (wordObj obj l₂ ⊗ (wordObj obj l₃ ⊗ (wordObj obj l₄ ⊗
        (wordObj obj l₅ ⊗ wordObj obj l₆)))) :=
  (appendIso obj l₁ _).hom ≫ wordObj obj l₁ ◁ ((appendIso obj l₂ _).hom ≫
    wordObj obj l₂ ◁ ((appendIso obj l₃ _).hom ≫ wordObj obj l₃ ◁ ((appendIso obj l₄ _).hom ≫
      wordObj obj l₄ ◁ (appendIso obj l₅ l₆).hom)))

/-- A matching of a word in which every pair that starts between partners ends between them
has cups. -/
theorem exists_isCups_of_between [DecidableEq α] {C : Type*} [Category C] [MonoidalCategory C]
    {obj : α → C} (cup : ∀ a, 𝟙_ C ⟶ obj a ⊗ obj (σ a)) (hinv : Function.Involutive σ)
    (hne : ∀ a, σ a ≠ a) {l : List α} (hl : l.Nodup) (hcl : ∀ x ∈ l, σ x ∈ l)
    (hb : ∀ l₁ x l₂ l₃, l = l₁ ++ x :: (l₂ ++ σ x :: l₃) → ∀ z ∈ l₂, σ z ∈ l₂) :
    ∃ f, IsCups σ cup l f := by
  refine exists_isCups cup hinv hne l hl hcl fun x hx z hz h₁ h₂ => ?_
  obtain ⟨l₁, r, rfl⟩ := List.append_of_mem hx
  obtain ⟨-, hxr, hd⟩ := List.nodup_append.1 hl
  obtain ⟨hx', hr⟩ := List.nodup_cons.1 hxr
  have hid : ∀ w ∈ r, (l₁ ++ x :: r).idxOf w = l₁.length + 1 + r.idxOf w := fun w hw => by
    rw [List.idxOf_append_of_notMem fun h => hd _ h _ (List.mem_cons_of_mem _ hw) rfl,
      List.idxOf_cons_ne _ (by rintro rfl; exact hx' hw)]
    omega
  have hx₀ : (l₁ ++ x :: r).idxOf x = l₁.length := by
    rw [List.idxOf_append_of_notMem fun h => hd _ h _ List.mem_cons_self rfl,
      List.idxOf_cons_self]
    omega
  have hlate : ∀ w ∈ l₁ ++ x :: r, l₁.length < (l₁ ++ x :: r).idxOf w → w ∈ r := fun w hw h => by
    rcases List.mem_append.1 hw with hw' | hw'
    · rw [List.idxOf_append_of_mem hw'] at h
      exact absurd (List.idxOf_lt_length_of_mem hw') (by omega)
    · exact (List.mem_cons.1 hw').resolve_left fun e => by rw [e, hx₀] at h; omega
  obtain ⟨l₂, l₃, rfl⟩ := List.append_of_mem (hlate _ (hcl x hx) (by omega))
  obtain ⟨-, hs, hd'⟩ := List.nodup_append.1 hr
  have hσi : (l₂ ++ σ x :: l₃).idxOf (σ x) = l₂.length := by
    rw [List.idxOf_append_of_notMem fun h => hd' _ h _ List.mem_cons_self rfl,
      List.idxOf_cons_self]
    omega
  have hzr := hlate z hz (by omega)
  rw [hid z hzr, hid (σ x) (by simp), hσi] at h₂
  have hz₂ : z ∈ l₂ := by
    by_contra hn
    rw [List.idxOf_append_of_notMem hn] at h₂
    omega
  have hw := hb l₁ x l₂ l₃ rfl z hz₂
  rw [hx₀, hid (σ z) (by simp [hw]), hid (σ x) (by simp), hσi, List.idxOf_append_of_mem hw]
  have := List.idxOf_lt_length_of_mem hw
  omega

end Word

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} (L : PlaquetteCurves Γ P) (act : P → Bool) (dir : E → D)

/-- A list of points with those on curves that are not selected left out. -/
noncomputable def selectPoints (l : List (Γ.SidePoint L.mid L.corner)) :
    List (Γ.SidePoint L.mid L.corner) :=
  l.filter fun x => act (pointCurve L x)

/-- The selected points of the bundle on an edge in one sheet. -/
noncomputable def bundleWord (e : E) (top : Bool) : List (Γ.SidePoint L.mid L.corner) :=
  selectPoints L act (edgeWord L dir e top)

/-- The selected points on a corner of a root, from across the corner at a fusion vertex. -/
noncomputable def cornerWord (r : D) (out : Bool) (i : Fin 3) :
    List (Γ.SidePoint L.mid L.corner) :=
  selectPoints L act (sideWord L (wordCorner Γ r out i) true out out)

/-- The word in the sheet `top` of the corner `i` of a root. -/
noncomputable def cornerSheet (r : D) (out : Bool) (i : Fin 3) (top : Bool) :
    List (Γ.SidePoint L.mid L.corner) :=
  bif top then (cornerWord L act r out i).map joinPoint else cornerWord L act r out i

/-- The word of the open vertex of a root in one sheet. -/
noncomputable def vertexWord (r : D) (out top : Bool) : List (Γ.SidePoint L.mid L.corner) :=
  ((bundleWord L act dir (Γ.edge r) top).map joinPoint).reverse ++
    (cornerSheet L act r out 0 top ++
      (bundleWord L act dir (Γ.edge (Γ.firstLeg dir r)) top ++
        (cornerSheet L act r out 1 top ++
          (bundleWord L act dir (Γ.edge (Γ.secondLeg dir r)) top ++
            cornerSheet L act r out 2 top))))

/-- The chords of the word of a vertex, seen from across the sides at a fusion vertex. -/
def vertexChord (out : Bool) (x : Γ.SidePoint L.mid L.corner) : Γ.SidePoint L.mid L.corner :=
  bif out then joinPoint (L.chord (joinPoint x)) else L.chord x

variable {L}

/-- The chords of a vertex reverse the direction and keep the label. -/
theorem pointLabel_vertexChord {S : Type*} (lab : P → S) (out : Bool)
    (x : Γ.SidePoint L.mid L.corner) :
    pointLabel L lab (vertexChord L out x) =
      ((pointLabel L lab x).1, !(pointLabel L lab x).2) := by
  cases out
  · exact pointLabel_chord lab x
  · simp only [vertexChord, cond_true, pointLabel_joinPoint, pointLabel_chord, Bool.not_not]

/-- The chords of a vertex are an involution. -/
theorem involutive_vertexChord (out : Bool) : Function.Involutive (vertexChord L out) := by
  intro x
  cases out
  · exact L.chord_chord x
  · simp only [vertexChord, cond_true, L.isCurveFamily.involutive_join _, L.chord_chord]

variable (L) {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M} (lab : P → M)

variable (T) in
/-- The sheeted object of a pair of words of points. -/
noncomputable abbrev sheetPair (w : Bool → List (Γ.SidePoint L.mid L.corner)) : T.Obj × T.Obj :=
  (pointsObj T (pointLabel L lab) (w false), pointsObj T (pointLabel L lab) (w true))

variable (T) in
/-- The strings of the selected curves on an edge. -/
noncomputable def netBundle (e : E) : T.Obj :=
  (tensor T.Obj).obj (sheetPair L T lab (bundleWord L act dir e))

/-- The cups of a vertex, sheet by sheet, split at the six sides. -/
noncomputable def vertexCups (r : D) (out : Bool) :
    𝟙_ (T.Obj × T.Obj) ⟶
      sheetPair L T lab (fun top => ((bundleWord L act dir (Γ.edge r) top).map joinPoint).reverse) ⊗
        (sheetPair L T lab (cornerSheet L act r out 0) ⊗
          (sheetPair L T lab (bundleWord L act dir (Γ.edge (Γ.firstLeg dir r))) ⊗
            (sheetPair L T lab (cornerSheet L act r out 1) ⊗
              (sheetPair L T lab (bundleWord L act dir (Γ.edge (Γ.secondLeg dir r))) ⊗
                sheetPair L T lab (cornerSheet L act r out 2))))) :=
  (wordCups (pointLabel_vertexChord lab out) (vertexWord L act dir r out false) ≫
      sixSplit _ _ _ _ _ _ _,
    wordCups (pointLabel_vertexChord lab out) (vertexWord L act dir r out true) ≫
      sixSplit _ _ _ _ _ _ _)

/-- The open vertex of the selected curves at a root. -/
noncomputable def netFamily (B : T.Braiding) (r : D) (out : Bool) :
    SplitFamily (netBundle L act dir T lab (Γ.edge r))
      (netBundle L act dir T lab (Γ.edge (Γ.firstLeg dir r)))
      (netBundle L act dir T lab (Γ.edge (Γ.secondLeg dir r))) :=
  letI := B.braidedCategory
  openFamily B _ (bundleCap (pointLabel_joinPoint (L := L) lab) B (bundleWord L act dir (Γ.edge r)))
    (vertexCups L act dir lab r out)
    (rimCap (pointLabel_joinPoint (L := L) lab) B (cornerWord L act r out 0))
    (rimCap (pointLabel_joinPoint (L := L) lab) B (cornerWord L act r out 1))
    (rimCap (pointLabel_joinPoint (L := L) lab) B (cornerWord L act r out 2))

variable [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]

/-- The kernels of the selected curves: open vertices at splitting roots, their mirrors at
fusion roots. -/
noncomputable def netKernels (B : T.Braiding) (b : {dir : E → D // Γ.IsBranching dir}) :
    BundleKernels Γ b (netBundle L act b.1 T lab) := fun r =>
  if b.1 (Γ.edge r) = r then (netFamily L act b.1 lab B r true).mirror.kernel
  else (netFamily L act b.1 lab B r false).kernel

/-- The operator of the selected curves with their labels. -/
noncomputable def netOperator (B : T.Braiding) (b : {dir : E → D // Γ.IsBranching dir}) :
    EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) →L[ℂ]
      EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) :=
  networkOperator Γ b (netBundle L act b.1 T lab) (netKernels L act lab B b)

/-! ### The word of a vertex is the word of its hexagon -/

variable {L act dir}

omit [DecidableEq V] [Fintype V] [Fintype E] [DecidableEq E]

/-- Selection commutes with going to the other side. -/
theorem selectPoints_map_joinPoint (l : List (Γ.SidePoint L.mid L.corner)) :
    selectPoints L act (l.map joinPoint) = (selectPoints L act l).map joinPoint := by
  simp only [selectPoints, List.filter_map, Function.comp_def, pointCurve_joinPoint]

/-- The corner seen from the other sheet. -/
theorem map_joinPoint_sideWord (d : D) (top up : Bool) :
    (sideWord L d true top up).map joinPoint = sideWord L d true (!top) up := by
  cases up <;> simp [sideWord, List.map_reverse, Function.comp_def, joinPoint]

/-- A side read backwards. -/
theorem reverse_sideWord (d : D) (c top up : Bool) :
    (sideWord L d c top up).reverse = sideWord L d c top (!up) := by
  cases up <;> simp [sideWord]

/-- Selection commutes with reading backwards. -/
theorem reverse_selectPoints (l : List (Γ.SidePoint L.mid L.corner)) :
    (selectPoints L act l).reverse = selectPoints L act l.reverse :=
  List.filter_reverse.symm

/-- The other side of the other side of every point of a word. -/
theorem map_joinPoint_map_joinPoint (l : List (Γ.SidePoint L.mid L.corner)) :
    (l.map joinPoint).map joinPoint = l := by
  rw [List.map_map, L.isCurveFamily.involutive_join.comp_self, List.map_id]

/-- **The word of a vertex is the selected word of its hexagon**, seen from across the sides at a
fusion vertex. -/
theorem vertexWord_eq (hdir : Γ.IsBranching dir) {r : D} (hr : Γ.IsRoot dir r) {out : Bool}
    (hout : dir (Γ.edge r) = r ↔ out = true) (top : Bool) :
    vertexWord L act dir r out top =
      (selectPoints L act (hexagonWord L r out top)).map
          (bif out then joinPoint else _root_.id) := by
  have head : ∀ d, dir (Γ.edge d) ≠ d → Γ.flip (dir (Γ.edge d)) = d := fun d hd =>
    ((((Γ.edge_eq_iff (dir (Γ.edge d)) d).1 (hdir.1 _)).resolve_left (Ne.symm hd))).symm
  obtain ⟨h1, h2⟩ := hr
  cases out
  · have ho : dir (Γ.edge r) ≠ r := fun h => Bool.noConfusion (hout.1 h)
    have l1 := not_not.1 fun h => ho (h1.2 h)
    have l2 := not_not.1 fun h => ho (h2.2 h)
    have e0 := map_joinPoint_edgeWord (L := L) dir (Γ.edge r) top
    rw [head r ho, edgeWord] at e0
    have hc : ∀ i, cornerSheet L act r false i top =
        selectPoints L act (sideWord L (wordCorner Γ r false i) true top false) := fun i => by
      cases top <;>
        simp [cornerSheet, cornerWord, ← selectPoints_map_joinPoint, map_joinPoint_sideWord]
    simp only [cond_false, List.map_id, hexagonWord, vertexWord, bundleWord, hc,
      ← selectPoints_map_joinPoint, reverse_selectPoints, CombinatorialMapB.firstLeg,
      CombinatorialMapB.secondLeg, if_neg ho, edgeWord, l1, l2, wordFirst, wordSecond, e0,
      reverse_sideWord, Bool.not_true]
    simp only [selectPoints, List.filter_append]
  · have ho : dir (Γ.edge r) = r := hout.2 rfl
    have l1 := h1.1 ho
    have l2 := h2.1 ho
    have e1 := map_joinPoint_edgeWord (L := L) dir (Γ.edge (Γ.rot r)) top
    have e2 := map_joinPoint_edgeWord (L := L) dir (Γ.edge (Γ.rot (Γ.rot r))) top
    rw [head _ l1] at e1
    rw [head _ l2] at e2
    have hc : ∀ i, cornerSheet L act r true i top =
        (selectPoints L act (sideWord L (wordCorner Γ r true i) true top true)).map joinPoint :=
      fun i => by
      cases top <;>
        simp [cornerSheet, cornerWord, ← selectPoints_map_joinPoint, map_joinPoint_sideWord]
    have i1 := congrArg (List.map joinPoint) e1
    have i2 := congrArg (List.map joinPoint) e2
    rw [map_joinPoint_map_joinPoint, edgeWord] at i1 i2
    simp only [cond_true, hexagonWord, vertexWord, bundleWord, hc,
      CombinatorialMapB.firstLeg, CombinatorialMapB.secondLeg, wordFirst, wordSecond,
      edgeWord, i1, i2, ho, if_true, selectPoints_map_joinPoint, ← List.map_reverse,
          reverse_selectPoints,
      reverse_sideWord, Bool.not_false]
    simp only [selectPoints, List.filter_append, List.map_append]

/-- The word of a hexagon has no point twice. -/
theorem nodup_hexagonWord (r : D) (out top : Bool) : (hexagonWord L r out top).Nodup := by
  refine (pairwise_hexagonWord (L := L) r out top).imp ?_
  intro x y h e
  subst e
  cases out <;> exact lt_irrefl _ h

variable {lab : P → M}

/-- **The cups of a vertex are those of its chords.** -/
theorem isCups_vertexCups (hdir : Γ.IsBranching dir) {r : D} (hr : Γ.IsRoot dir r) {out : Bool}
    (hout : dir (Γ.edge r) = r ↔ out = true) (top : Bool) :
    (vertexWord L act dir r out top).Nodup ∧
      IsCups (obj := fun x => pointObj T (pointLabel L lab x)) (vertexChord L out)
        (cupAt (pointLabel_vertexChord lab out)) (vertexWord L act dir r out top)
        (wordCups (pointLabel_vertexChord lab out) (vertexWord L act dir r out top)) := by
  classical
  set g : Γ.SidePoint L.mid L.corner → Γ.SidePoint L.mid L.corner :=
    bif out then joinPoint else _root_.id with hg
  have hgi : Function.Involutive g := by
    cases out
    · exact fun _ => rfl
    · exact L.isCurveFamily.involutive_join
  have hσ : ∀ x, vertexChord L out x = g (L.chord (g x)) := fun x => by
    cases out <;> rfl
  have hw := vertexWord_eq (L := L) (act := act) hdir hr hout top
  rw [← hg] at hw
  have hnd : (vertexWord L act dir r out top).Nodup := by
    rw [hw]
    exact ((nodup_hexagonWord r out top).filter _).map hgi.injective
  refine ⟨hnd, isCups_wordCups _ (exists_isCups_of_between _ (involutive_vertexChord out)
    (fun a e => L.chord_ne (g a) (hgi.injective (by rw [← hσ, e, hgi a]))) hnd ?_ ?_)⟩
  · intro x hx
    rw [hw, List.mem_map] at hx ⊢
    obtain ⟨y, hy, rfl⟩ := hx
    refine ⟨L.chord y, ?_, by rw [hσ, hgi y]⟩
    simp only [selectPoints, List.mem_filter] at hy ⊢
    exact ⟨chord_mem_hexagonWord hy.1, by rw [pointCurve_chord]; exact hy.2⟩
  · intro l₁ x l₂ l₃ h z hz
    rw [hw] at h
    obtain ⟨a₁, r₁, h₁, rfl, k₁⟩ := List.map_eq_append_iff.1 h
    obtain ⟨y, r₂, rfl, rfl, k₂⟩ := List.map_eq_cons_iff.1 k₁
    obtain ⟨a₂, r₃, rfl, rfl, k₃⟩ := List.map_eq_append_iff.1 k₂
    obtain ⟨y', a₃, rfl, hy', rfl⟩ := List.map_eq_cons_iff.1 k₃
    obtain rfl : y' = L.chord y := hgi.injective (by rw [hy', hσ, hgi y])
    obtain ⟨b₁, s₁, hs₁, rfl, hf⟩ := List.filter_eq_append_iff.1 h₁
    obtain ⟨b₂, s₂, rfl, -, -, hf'⟩ := List.filter_eq_cons_iff.1 hf
    obtain ⟨b₃, s₃, rfl, rfl, hf''⟩ := List.filter_eq_append_iff.1 hf'
    obtain ⟨b₄, s₄, rfl, hb₄, -, -⟩ := List.filter_eq_cons_iff.1 hf''
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hz
    obtain ⟨hu, hact⟩ := List.mem_filter.1 hu
    have hsplit : hexagonWord L r out top =
        (b₁ ++ b₂) ++ y :: ((b₃ ++ b₄) ++ L.chord y :: s₄) := by
      rw [hs₁]
      simp
    have hact' : act (pointCurve L (L.chord u)) = true := by rw [pointCurve_chord]; exact hact
    refine List.mem_map.2 ⟨L.chord u, List.mem_filter.2 ⟨?_, hact'⟩, by rw [hσ, hgi u]⟩
    exact (List.mem_append.1 (chord_mem_of_between hsplit
        (List.mem_append_left b₄ hu))).resolve_right
      fun hm => hb₄ _ hm hact'

end LatticeConjectures.Modular
