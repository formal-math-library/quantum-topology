/-
Edges between runs are carried on by layers and come from crossings.
-/
import Canon.Lemmas.FloerLinks.CautisKamnitzer.Cube.Invariant

/-!
# Edges between the runs of the layers

A layer carries an edge between runs to one between the longer runs, and the map of the layers of
the two resolutions of a crossing is an edge between the runs that end in them.

## Main definitions

* `FloerLinks.LayerCube.runIso`, `FloerLinks.LayerCube.pieceObjIso`,
  `FloerLinks.LayerCube.crossingObjIso`

## Main results

* `FloerLinks.LayerCube.IsRunEdge.append`, `FloerLinks.LayerCube.isRunEdge_crossing`
* `FloerLinks.LayerCube.append_app`, `FloerLinks.LayerCube.crossing_app`
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry GradedRingDiagram Diagram

open CautisKamnitzer

namespace FloerLinks.LayerCube

open StateLayers FlatResolution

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

/-- The evaluation of a carried map. -/
theorem append_app {W W' : List LayerStep} {m : ℕ} {hW : lastRow afterLayer W 0 = m}
    {hW' : lastRow afterLayer W' 0 = m} (f : pointRun (w := w) hN W m hW ⟶ pointRun hN W' m hW')
    (s : LayerStep) (hm : m < N) (hm' : afterLayer s m < N) :
    (pieceObjIso hN hW s hm hm').inv ≫
        (kernelTransform w (layerKernel w N s m hm.le hm'.le)).map (f ⟨hm⟩) ≫
          (pieceObjIso hN hW' s hm hm').hom = appendMap hN f s ⟨hm'⟩ := by
  have h := (layerStepEvalIso w N s hm hm').hom.naturality f
  simp only [Functor.comp_map] at h
  exact conj_of_comparison ((rowEval w N (afterLayer s m) hm').mapIso (runIso hN hW s))
    ((rowEval w N (afterLayer s m) hm').mapIso (runIso hN hW' s)) _ _ _ _
    ((layerStepEvalIso w N s hm hm').hom.naturality f)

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
    ((layerStepEdge δ (m + 2) i b).app (pointRun hN W (m + 2) hW) ⟨hm⟩) _
    (by
      rw [layerStepEdge_app δ b hi hm]
      exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) ((crossingStepEvalIso w hi (!b) true hm).inv_hom_id_app _)).trans
          (Category.comp_id _)))))

end FloerLinks.LayerCube

end
