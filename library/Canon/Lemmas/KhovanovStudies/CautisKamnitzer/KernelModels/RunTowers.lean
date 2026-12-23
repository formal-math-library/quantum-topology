/-
Runs of the layers at the point and towers over them, checked cheaply.
-/
import Canon.Lemmas.FloerLinks.Homology.ShiftEdge
import Canon.Lemmas.FloerLinks.Homology.SplitTowerMaps
import Canon.Lemmas.KhovanovStudies.CautisKamnitzer.KernelModels.LayerEdges

/-!
# Towers over the runs of the layers

The layers of a state, applied to the structure sheaf of the point, run through objects of the
rows.  A tower of complexes over a sequence of layers has one piece for each state, the object of
its run shifted down by its height, and as connecting components the maps of the crossings,
carried along, up to sign.  This is the setting of `Cube/Invariant`, `Cube/RunEdges` and
`Cube/Renumber`, over the edges of `KernelModels/LayerEdges`.

## Main definitions

* `KhovanovStudies.KernelModels.run`, `KhovanovStudies.KernelModels.IsRunEdge`
* `KhovanovStudies.KernelModels.WordTower`, `KhovanovStudies.KernelModels.Built`

## Main results

* `KhovanovStudies.KernelModels.IsRunEdge.append`, `KhovanovStudies.KernelModels.isRunEdge_crossing`
* `KhovanovStudies.KernelModels.append_app`, `KhovanovStudies.KernelModels.crossing_app`
* `KhovanovStudies.KernelModels.WordTower.renumber`
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry GradedRingDiagram Diagram

open CautisKamnitzer

namespace KhovanovStudies.KernelModels

open StateLayers FlatResolution

section Towers

section Run

universe w' v v' u

variable {L : Type*} {K : Type w'} [CommRing K] {C : ℕ → Type u} [∀ n, Category.{v} (C n)]
  {next : L → ℕ → ℕ} (F : StepFunctors.{w', v, v'} K C next)

/-- The object at the end of a word. -/
def run : ∀ (W : List L) (n m : ℕ), lastRow next W n = m → C n → C m
  | [], n, m, h, X => (show n = m from h) ▸ X
  | s :: W, n, m, h, X => run W (next s n) m h ((F.step s n).obj X)

/-- A further step at the end. -/
theorem append_singleton_run : ∀ (A : List L) (s : L) (n k : ℕ) (hA : lastRow next A n = k)
    (h : lastRow next (A ++ [s]) n = next s k) (X : C n),
    run F (A ++ [s]) n (next s k) h X = (F.step s k).obj (run F A n k hA X)
  | [], _, n, k, hA, _, X => by
    obtain rfl : n = k := hA
    rfl
  | _ :: A, s, _, _, hA, h, _ => append_singleton_run A s _ _ hA h _

/-- The functor of a longer word at the start is that of the rest at the end of the first part. -/
theorem along_append_run : ∀ (A R : List L) (n m : ℕ) (hA : lastRow next A n = m) (X : C n),
    (F.along (A ++ R) n).obj X = (F.along R m).obj (run F A n m hA X)
  | [], R, n, m, hA, X => by
    obtain rfl : n = m := hA
    rfl
  | s :: A, R, n, m, hA, X => along_append_run A R _ m hA ((F.step s n).obj X)

/-- A lifted map at the start is the map at the end of the first part. -/
theorem liftNat_app_run {M M' : List L} {k : ℕ} (e : F.along M k ⟶ F.along M' k) :
    ∀ (A : List L) (n : ℕ) (hA : lastRow next A n = k) (X : C n),
      (F.liftNat e A n hA).app X =
        eqToHom (along_append_run F A M n k hA X) ≫ e.app (run F A n k hA X) ≫
          eqToHom (along_append_run F A M' n k hA X).symm
  | [], n, hA, X => by
    obtain rfl : n = k := hA
    exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  | s :: A, n, hA, X => liftNat_app_run e A _ hA _

end Run

variable {w : Fin 2 → ℤ} {N : ℕ} (hN : 0 < N)

/-- The run of a word of layers from the point. -/
abbrev pointRun (W : List LayerStep) (m : ℕ) (h : lastRow afterLayer W 0 = m) :
    RowCategory w N m :=
  run (layerFunctors w hN) W 0 m h (pointRow w N)

/-- A map between the runs of two words is an edge if, along every continuation, it induces the
lifted map of a crossing in them. -/
def IsRunEdge (δ : ResolutionMaps w N) {W W' : List LayerStep} {m : ℕ}
    {hW : lastRow afterLayer W 0 = m} {hW' : lastRow afterLayer W' 0 = m}
    (f : pointRun (w := w) hN W m hW ⟶ pointRun hN W' m hW') : Prop :=
  ∀ (R V V' : List LayerStep) (hV : V = W ++ R) (hV' : V' = W' ++ R),
    ∃ (A B : List LayerStep) (k i : ℕ) (b : Bool)
      (hs : V = A ++ .inr ((b, false), i) :: B) (hs' : V' = A ++ .inr ((!b, true), i) :: B)
      (hA : lastRow afterLayer A 0 = k),
      StepFunctors.liftMap (layerEdge δ hN B k i b) A hs hs' hA (pointRow w N) =
        (eqToHom ((congrArg (fun V => ((layerFunctors w hN).along V 0).obj (pointRow w N)) hV).trans
            (along_append_run (layerFunctors w hN) W R 0 m hW (pointRow w N))) ≫
          ((layerFunctors w hN).along R m).map f ≫
            eqToHom ((congrArg (fun V => ((layerFunctors w hN).along V 0).obj (pointRow w N))
              hV').trans (along_append_run (layerFunctors w hN) W' R 0 m hW'
                (pointRow w N))).symm).hom

/-- The height of a state. -/
def height {n : ℕ} (σ : Fin n → Bool) : ℤ := (Finset.univ.filter fun c => σ c = true).card

/-- The smoothings of a state, numbered by natural numbers. -/
def bit {n : ℕ} (σ : Fin n → Bool) (j : ℕ) : Bool := if h : j < n then σ ⟨j, h⟩ else false

/-- Two states are adjacent if the second sets one more smoothing to one. -/
def Adjacent {n : ℕ} (σ σ' : Fin n → Bool) : Prop :=
  ∃ c, σ c = false ∧ σ' = Function.update σ c true

/-- Setting a smoothing to one raises the height by one. -/
theorem Adjacent.height_eq {n : ℕ} {σ σ' : Fin n → Bool} (h : Adjacent σ σ') :
    height σ' = height σ + 1 := by
  classical
  obtain ⟨c, hc, rfl⟩ := h
  have h : (Finset.univ.filter fun d => Function.update σ c true d = true) =
      insert c (Finset.univ.filter fun d => σ d = true) := by
    ext d
    rcases eq_or_ne d c with rfl | hd <;> simp [*]
  rw [height, h, Finset.card_insert_of_notMem (by simp [hc]), height]
  push_cast
  rfl

variable (δ : ResolutionMaps w N)

/-- A tower over runs of words: each piece is the object at the end of a run shifted down by its
height, components join adjacent pieces alone, and each of these is the shift of an edge between
the runs, up to sign. -/
structure WordTower {m : ℕ} (hm : m < N) {ι : Type} [Fintype ι] (ht : ι → ℤ)
    (word : ι → List LayerStep) (adj : ι → ι → Prop)
    (B : CochainComplex (chartDiagram hm.le 2 w).Modules ℤ) where
  /-- The tower. -/
  tower : FloerLinks.SplitTower ι ht B
  /-- The words end in the row. -/
  last : ∀ x, lastRow afterLayer (word x) 0 = m
  /-- Each piece is the object of its run, shifted down by the height. -/
  pieceIso : ∀ x, DerivedCategory.Q.obj (tower.piece x) ≅
    (pointRun (w := w) hN (word x) m (last x) ⟨hm⟩)⟦-ht x⟧
  /-- Components out of adjacency vanish. -/
  support : ∀ x y, tower.component x y ≠ 0 → adj x y
  /-- The other components are shifts of edges, up to sign. -/
  edge : ∀ x y, adj x y → ∀ hxy : -ht y + 1 = -ht x, ∃ (r : ℤˣ)
    (f : pointRun (w := w) hN (word x) m (last x) ⟶ pointRun hN (word y) m (last y)),
    IsRunEdge hN δ f ∧ tower.component x y = (r : ℤ) • ((pieceIso x).hom ≫
      FloerLinks.shiftEdge (f ⟨hm⟩) (-ht x) (-ht y) hxy ≫
        (pieceIso y).inv⟦(1 : ℤ)⟧' )

/-- **A tower over the states that filters the value of a kernel**: over a family of words, one
for each state of `n` crossings, some complex has a tower and is the value at the point of the
kernel. -/
def Built {m : ℕ} (n : ℕ) (word : (Fin n → Bool) → List LayerStep)
    (K : Valued (N := N) w m) : Prop :=
  ∀ hm : m < N, ∃ B : CochainComplex (chartDiagram hm.le 2 w).Modules ℤ,
    Nonempty (WordTower hN δ hm height word Adjacent B) ∧
      Nonempty (DerivedCategory.Q.obj B ≅
        (kernelTransform w (K (Nat.zero_le N) hm.le)).obj (pointUnit w N))

variable {δ} in
/-- Renaming the row keeps towers. -/
theorem Built.cast {m m' n : ℕ} (e : m = m') {word : (Fin n → Bool) → List LayerStep}
    {K : Valued (N := N) w m} (h : Built hN δ n word K) :
    Built hN δ n word (_root_.cast (congrArg (Valued (N := N) w) e) K) := by
  subst e
  exact h

variable {δ} in
/-- Renumbering the crossings keeps towers. -/
theorem Built.congr {m n n' : ℕ} (e : n' = n) {word : (Fin n → Bool) → List LayerStep}
    {word' : (Fin n' → Bool) → List LayerStep}
    (hw : ∀ σ, word' σ = word fun c => σ (Fin.cast e.symm c))
    {K : Valued (N := N) w m} (h : Built hN δ n word K) : Built hN δ n' word' K := by
  subst e
  obtain rfl : word' = word := funext hw
  exact h

end Towers

section Edges

/-- A map conjugated by renamings, carried along a functor, is the carried map between renamings. -/
theorem map_conj_eqToIso {C D : Type*} [Category* C] [Category* D] (G : C ⥤ D) {X X' Y Y' : C}
    (a : Y = X) (a' : Y' = X') (g : Y ⟶ Y') {P P' : D} (p : P = G.obj X)
    (p' : P' = G.obj X') :
    eqToHom (p.trans (congrArg G.obj a.symm)) ≫ G.map g ≫
        eqToHom (p'.trans (congrArg G.obj a'.symm)).symm =
      eqToHom p ≫ G.map ((eqToIso a).inv ≫ g ≫ (eqToIso a').hom) ≫ eqToHom p'.symm := by
  subst a a' p p'
  simp

/-- Renamed ends of a map that two isomorphisms compare with another. -/
theorem conj_of_comparison {D : Type*} [Category* D] {a a' b b' c c' : D} (r : a ≅ b) (r' : a' ≅ b')
    (e : a ≅ c) (e' : a' ≅ c') (x : a ⟶ a') (y : c ⟶ c') (h : x ≫ e'.hom = e.hom ≫ y) :
    (e.symm ≪≫ r).inv ≫ y ≫ (e'.symm ≪≫ r').hom = r.inv ≫ x ≫ r'.hom := by
  simp [← reassoc_of% h]

variable {w : Fin 2 → ℤ} {N : ℕ} (hN : 0 < N)

/-- A longer run ends in a further row. -/
theorem lastRow_append_singleton {W : List LayerStep} {m : ℕ}
    (hW : lastRow afterLayer W 0 = m) (s : LayerStep) :
    lastRow afterLayer (W ++ [s]) 0 = afterLayer s m := by
  rw [lastRow_append, hW]
  rfl

/-- The run of a longer word is the layer applied to the shorter run. -/
def runIso {W : List LayerStep} {m : ℕ} (hW : lastRow afterLayer W 0 = m) (s : LayerStep) :
    (layerStepFunctor w N s m).obj (pointRun hN W m hW) ≅
      pointRun hN (W ++ [s]) (afterLayer s m) (lastRow_append_singleton hW s) :=
  eqToIso (append_singleton_run (layerFunctors w hN) W s 0 m hW
    (lastRow_append_singleton hW s) (pointRow w N)).symm

/-- The object of a longer run on a row that fits. -/
def pieceObjIso {W : List LayerStep} {m : ℕ} (hW : lastRow afterLayer W 0 = m) (s : LayerStep)
    (hm : m < N) (hm' : afterLayer s m < N) :
    (kernelTransform w (layerKernel w N s m hm.le hm'.le)).obj (pointRun hN W m hW ⟨hm⟩) ≅
      pointRun hN (W ++ [s]) (afterLayer s m) (lastRow_append_singleton hW s) ⟨hm'⟩ :=
  ((layerStepEvalIso w N s hm hm').app (pointRun hN W m hW)).symm ≪≫
    (rowEval w N (afterLayer s m) hm').mapIso (runIso hN hW s)

variable {δ : ResolutionMaps w N}

/-- The map of longer runs from a map of runs. -/
def appendMap {W W' : List LayerStep} {m : ℕ} {hW : lastRow afterLayer W 0 = m}
    {hW' : lastRow afterLayer W' 0 = m} (f : pointRun (w := w) hN W m hW ⟶ pointRun hN W' m hW')
    (s : LayerStep) :
    pointRun (w := w) hN (W ++ [s]) (afterLayer s m) (lastRow_append_singleton hW s) ⟶
      pointRun hN (W' ++ [s]) (afterLayer s m) (lastRow_append_singleton hW' s) :=
  (runIso hN hW s).inv ≫ (layerStepFunctor w N s m).map f ≫ (runIso hN hW' s).hom

/-- **A layer carries edges on.** -/
theorem IsRunEdge.append {W W' : List LayerStep} {m : ℕ} {hW : lastRow afterLayer W 0 = m}
    {hW' : lastRow afterLayer W' 0 = m} {f : pointRun hN W m hW ⟶ pointRun hN W' m hW'}
    (hf : IsRunEdge hN δ f) (s : LayerStep) : IsRunEdge hN δ (appendMap hN f s) := by
  intro R V V' hV hV'
  obtain ⟨A, B, k, i, b, hs, hs', hA, h⟩ := hf (s :: R) V V'
    (hV.trans (List.append_cons W s R).symm) (hV'.trans (List.append_cons W' s R).symm)
  refine ⟨A, B, k, i, b, hs, hs', hA, h.trans (congrArg ModuleCat.Hom.hom ?_)⟩
  unfold appendMap runIso
  refine map_conj_eqToIso ((layerFunctors w hN).along R (afterLayer s m)) _ _
    ((layerStepFunctor w N s m).map f)
    ((congrArg (fun V => ((layerFunctors w hN).along V 0).obj (pointRow w N)) hV).trans
      (along_append_run (layerFunctors w hN) (W ++ [s]) R 0 _ _ (pointRow w N)))
    ((congrArg (fun V => ((layerFunctors w hN).along V 0).obj (pointRow w N)) hV').trans
      (along_append_run (layerFunctors w hN) (W' ++ [s]) R 0 _ _ (pointRow w N)))

/-- The value at one place of a map between values of a functor to families, conjugated by two
isomorphisms that evaluate to given ones. -/
theorem eval_conj_map {R D : Type*} [Category* R] [Category* D] {I : Type*} {C : I → Type*}
    [∀ i, Category* (C i)] {i : I} {S : R ⥤ ∀ i, C i} {E₀ : R ⥤ D} {T : D ⥤ C i}
    (ε : S ⋙ Pi.eval C i ≅ E₀ ⋙ T) {Y Y' : R} {Z Z' : ∀ i, C i} (r : S.obj Y ≅ Z)
    (r' : S.obj Y' ≅ Z') (f : Y ⟶ Y') :
    ((ε.app Y).symm ≪≫ (Pi.eval C i).mapIso r).inv ≫ T.map (E₀.map f) ≫
      ((ε.app Y').symm ≪≫ (Pi.eval C i).mapIso r').hom = (r.inv ≫ S.map f ≫ r'.hom) i :=
  (conj_of_comparison ((Pi.eval C i).mapIso r) ((Pi.eval C i).mapIso r') (ε.app Y) (ε.app Y')
    ((Pi.eval C i).map (S.map f)) _ (ε.hom.naturality f)).trans rfl

/-- The evaluation of a carried map. -/
theorem append_app {W W' : List LayerStep} {m : ℕ} {hW : lastRow afterLayer W 0 = m}
    {hW' : lastRow afterLayer W' 0 = m} (f : pointRun (w := w) hN W m hW ⟶ pointRun hN W' m hW')
    (s : LayerStep) (hm : m < N) (hm' : afterLayer s m < N) :
    (pieceObjIso hN hW s hm hm').inv ≫
        (kernelTransform w (layerKernel w N s m hm.le hm'.le)).map (f ⟨hm⟩) ≫
          (pieceObjIso hN hW' s hm hm').hom = appendMap hN f s ⟨hm'⟩ :=
  eval_conj_map (C := rowModules w N (afterLayer s m)) (layerStepEvalIso w N s hm hm')
    (runIso hN hW s) (runIso hN hW' s) f

variable (δ) in
/-- The map of the runs that end in the two resolutions of a crossing. -/
def crossingMap {W : List LayerStep} {k : ℕ} (hW : lastRow afterLayer W 0 = k) (i : ℕ) (b : Bool) :
    pointRun (w := w) hN (W ++ [.inr ((b, false), i)]) k
        (lastRow_append_singleton hW (.inr ((b, false), i))) ⟶
      pointRun hN (W ++ [.inr ((!b, true), i)]) k
        (lastRow_append_singleton hW (.inr ((!b, true), i))) :=
  (runIso hN hW (.inr ((b, false), i))).inv ≫
    (layerStepEdge δ k i b).app (pointRun hN W k hW) ≫
      (runIso hN hW (.inr ((!b, true), i))).hom

/-- **The maps of a crossing are edges.** -/
theorem isRunEdge_crossing {W : List LayerStep} {k : ℕ} (hW : lastRow afterLayer W 0 = k) (i : ℕ)
    (b : Bool) : IsRunEdge hN δ (crossingMap hN δ hW i b) := by
  intro R V V' hV hV'
  refine ⟨W, R, k, i, b, hV.trans (List.append_cons W _ R).symm,
    hV'.trans (List.append_cons W _ R).symm, hW, congrArg ModuleCat.Hom.hom ?_⟩
  rw [liftNat_app_run]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  unfold crossingMap runIso
  refine map_conj_eqToIso ((layerFunctors w hN).along R k) _ _
    ((layerStepEdge δ k i b).app (pointRun hN W k hW))
    ((congrArg (fun V => ((layerFunctors w hN).along V 0).obj (pointRow w N)) hV).trans
      (along_append_run (layerFunctors w hN) (W ++ [_]) R 0 _ _ (pointRow w N)))
    ((congrArg (fun V => ((layerFunctors w hN).along V 0).obj (pointRow w N)) hV').trans
      (along_append_run (layerFunctors w hN) (W ++ [_]) R 0 _ _ (pointRow w N)))

/-- The object of a run that ends in a resolution of a crossing, on a row that fits. -/
def crossingObjIso {W : List LayerStep} {m : ℕ} (hW : lastRow afterLayer W 0 = m + 2) {i : ℕ}
    (hi : i < m + 1) (b e : Bool) (hm : m + 2 < N) :
    ((selfTransform hm.le 2 w).obj (resolutionKernel w hm.le b e ⟨i, hi⟩)).obj
        (pointRun hN W (m + 2) hW ⟨hm⟩) ≅
      pointRun hN (W ++ [.inr ((b, e), i)]) (m + 2)
        (lastRow_append_singleton hW (.inr ((b, e), i))) ⟨hm⟩ :=
  ((crossingStepEvalIso w hi b e hm).app (pointRun hN W (m + 2) hW)).symm ≪≫
    (rowEval w N (m + 2) hm).mapIso (runIso hN hW (.inr ((b, e), i)))

/-- The evaluation of the map of a crossing on a row that fits. -/
theorem crossing_app {W : List LayerStep} {m : ℕ} (hW : lastRow afterLayer W 0 = m + 2) {i : ℕ}
    (hi : i < m + 1) (b : Bool) (hm : m + 2 < N) :
    (crossingObjIso hN hW hi b false hm).inv ≫
        ((selfTransform hm.le 2 w).map (δ m hm.le b ⟨i, hi⟩)).app
            (pointRun hN W (m + 2) hW ⟨hm⟩) ≫
          (crossingObjIso hN hW hi (!b) true hm).hom =
      crossingMap hN δ hW i b ⟨hm⟩ :=
  conj_of_comparison ((rowEval w N (m + 2) hm).mapIso (runIso hN hW (.inr ((b, false), i))))
    ((rowEval w N (m + 2) hm).mapIso (runIso hN hW (.inr ((!b, true), i))))
    ((crossingStepEvalIso w hi b false hm).app (pointRun hN W (m + 2) hW))
    ((crossingStepEvalIso w hi (!b) true hm).app (pointRun hN W (m + 2) hW))
    ((rowEval w N (m + 2) hm).map ((layerStepEdge δ (m + 2) i b).app (pointRun hN W (m + 2) hW))) _
    (((crossingStepEvalIso w hi (!b) true hm).app _).eq_comp_inv.1
      ((layerStepEdge_app δ b hi hm _).trans (Category.assoc _ _ _).symm))

end Edges

section Renumber

/-- A state of one crossing more is a state with the smoothing of the last crossing. -/
def stateSum (n : ℕ) : (Fin (n + 1) → Bool) ≃ (Fin n → Bool) ⊕ (Fin n → Bool) where
  toFun σ := bif σ (Fin.last n) then .inr (Fin.init σ) else .inl (Fin.init σ)
  invFun := Sum.elim (fun τ => Fin.snoc τ false) fun τ => Fin.snoc τ true
  left_inv σ := by
    have hs := Fin.snoc_init_self σ
    cases h : σ (Fin.last n) <;> rw [h] at hs <;> simpa [h] using hs
  right_inv := by
    rintro (τ | τ) <;> simp

theorem stateSum_symm_inl {n : ℕ} (τ : Fin n → Bool) :
    (stateSum n).symm (.inl τ) = Fin.snoc τ false :=
  rfl

theorem stateSum_symm_inr {n : ℕ} (τ : Fin n → Bool) :
    (stateSum n).symm (.inr τ) = Fin.snoc τ true :=
  rfl

/-- The height of a state with one smoothing more. -/
theorem height_snoc {n : ℕ} (τ : Fin n → Bool) (s : Bool) :
    height (Fin.snoc τ s : Fin (n + 1) → Bool) = height τ + bif s then 1 else 0 := by
  classical
  have h : ∀ {k : ℕ} (σ : Fin k → Bool), height σ = ∑ c, if σ c = true then (1 : ℤ) else 0 := by
    intro k σ
    rw [height, Finset.card_filter]
    push_cast
    rfl
  rw [h, h, Fin.sum_univ_castSucc]
  cases s <;> simp

/-- Adjacency of states with one crossing more. -/
theorem adjacent_snoc_iff {n : ℕ} (τ τ' : Fin n → Bool) (s s' : Bool) :
    Adjacent (Fin.snoc τ s : Fin (n + 1) → Bool) (Fin.snoc τ' s') ↔
      (s = s' ∧ Adjacent τ τ') ∨ (s = false ∧ s' = true ∧ τ' = τ) := by
  constructor
  · rintro ⟨c, hc, h⟩
    induction c using Fin.lastCases with
    | last =>
      rw [Fin.update_snoc_last] at h
      obtain ⟨h₁, h₂⟩ := Fin.snoc_inj.1 h
      exact Or.inr ⟨by simpa using hc, h₂, h₁⟩
    | cast c =>
      rw [← Fin.snoc_update] at h
      obtain ⟨h₁, h₂⟩ := Fin.snoc_inj.1 h
      exact Or.inl ⟨h₂.symm, c, by simpa using hc, h₁⟩
  · rintro (⟨rfl, c, hc, rfl⟩ | ⟨rfl, rfl, rfl⟩)
    · exact ⟨c.castSucc, by simpa using hc, Fin.snoc_update ..⟩
    · exact ⟨Fin.last n, by simp, (Fin.update_snoc_last ..).symm⟩

variable {w : Fin 2 → ℤ} {N : ℕ} (hN : 0 < N)

/-- The piece over a renamed word at a renamed height. -/
def renamePiece {m : ℕ} (hm : m < N) {W W' : List LayerStep} (e : W' = W)
    (hW : lastRow afterLayer W 0 = m) (hW' : lastRow afterLayer W' 0 = m) {a a' : ℤ} (ea : a' = a) :
    (pointRun (w := w) hN W m hW ⟨hm⟩)⟦a⟧ ≅ (pointRun hN W' m hW' ⟨hm⟩)⟦a'⟧ :=
  eqToIso (by subst e ea; rfl)

variable {hN} {δ : ResolutionMaps w N}

/-- Renamed words and heights keep the shifts of edges. -/
theorem edge_rename {m : ℕ} {hm : m < N} {W W' V V' : List LayerStep} (eV : V = W) (eV' : V' = W')
    {hW : lastRow afterLayer W 0 = m} {hW' : lastRow afterLayer W' 0 = m}
    {hV : lastRow afterLayer V 0 = m} {hV' : lastRow afterLayer V' 0 = m} {a a' c c' : ℤ}
    (ec : c = a) (ec' : c' = a') {h : a' + 1 = a} {h' : c' + 1 = c}
    {P P' : DerivedCategory (chartDiagram hm.le 2 w).Modules}
    {π : P ≅ (pointRun (w := w) hN W m hW ⟨hm⟩)⟦a⟧}
    {π' : P' ≅ (pointRun (w := w) hN W' m hW' ⟨hm⟩)⟦a'⟧} {C : P ⟶ P'⟦(1 : ℤ)⟧}
    (hC : ∃ (r : ℤˣ) (f : pointRun (w := w) hN W m hW ⟶ pointRun hN W' m hW'),
      IsRunEdge hN δ f ∧ C = (r : ℤ) • (π.hom ≫ FloerLinks.shiftEdge (f ⟨hm⟩) a a' h ≫
        π'.inv⟦(1 : ℤ)⟧' )) :
    ∃ (r : ℤˣ) (f : pointRun (w := w) hN V m hV ⟶ pointRun hN V' m hV'),
      IsRunEdge hN δ f ∧ C = (r : ℤ) • ((π ≪≫ renamePiece hN hm eV hW hV ec).hom ≫
        FloerLinks.shiftEdge (f ⟨hm⟩) c c' h' ≫
          (π' ≪≫ renamePiece hN hm eV' hW' hV' ec').inv⟦(1 : ℤ)⟧' ) := by
  subst eV eV' ec ec'
  obtain ⟨r, f, hf, hC⟩ := hC
  exact ⟨r, f, hf, by simpa [renamePiece] using hC⟩

/-- **Renumbering the pieces.** -/
def WordTower.renumber {m : ℕ} {hm : m < N} {ι κ : Type} [Fintype ι] [Fintype κ] {ht : ι → ℤ}
    {hk : κ → ℤ} {word : ι → List LayerStep} {word' : κ → List LayerStep} {adj : ι → ι → Prop}
    {adj' : κ → κ → Prop} {B : CochainComplex (chartDiagram hm.le 2 w).Modules ℤ}
    (T : WordTower hN δ hm ht word adj B) (e : κ ≃ ι) (hh : ∀ x, hk x = ht (e x))
    (hw : ∀ x, word' x = word (e x)) (ha : ∀ x y, adj' x y ↔ adj (e x) (e y)) :
    WordTower hN δ hm hk word' adj' B where
  tower := T.tower.reindex e hh (Iso.refl B)
  last x := by rw [hw]; exact T.last _
  pieceIso x := T.pieceIso (e x) ≪≫
    renamePiece hN hm (hw x) (T.last _) _ (neg_inj.2 (hh x))
  support x y hxy := (ha x y).2 (T.support _ _ fun h0 => hxy
    ((T.tower.component_reindex e hh (Iso.refl B) x y).trans h0))
  edge x y hxy h := by
    rw [FloerLinks.SplitTower.component_reindex]
    exact edge_rename (hw x) (hw y) _ _
      (T.edge _ _ ((ha x y).1 hxy) (by rw [← hh, ← hh]; exact h))

end Renumber

end KhovanovStudies.KernelModels

end
