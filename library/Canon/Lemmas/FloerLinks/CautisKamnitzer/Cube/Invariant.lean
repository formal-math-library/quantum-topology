/-
Runs of the layers at the point and towers over them.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.Heights
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.LayerEdges
import Canon.Lemmas.FloerLinks.Homology.ShiftEdge
import Canon.Lemmas.FloerLinks.Homology.SplitTower

/-!
# Towers over the runs of the layers

The layers of a state, applied to the structure sheaf of the point, run through objects of the
rows.  A tower of complexes over a sequence of layers has one piece for each state, the object of
its run shifted down by its height, and as connecting components the maps of the crossings,
carried along, up to sign.  It filters a complex of the value of the unoriented kernel.

## Main definitions

* `FloerLinks.LayerCube.run`, `FloerLinks.LayerCube.IsRunEdge`
* `FloerLinks.LayerCube.WordTower`, `FloerLinks.LayerCube.Built`

## Main results

* `FloerLinks.LayerCube.along_append_run`, `FloerLinks.LayerCube.liftNat_app_run`
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry GradedRingDiagram Diagram

open CautisKamnitzer

namespace FloerLinks.LayerCube

open StateLayers FlatResolution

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

end FloerLinks.LayerCube

end
