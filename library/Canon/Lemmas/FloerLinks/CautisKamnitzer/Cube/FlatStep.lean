/-
A layer without crossing carries a tower on.
-/
import Canon.Lemmas.FloerLinks.CautisKamnitzer.Cube.CrossingComplexes
import Canon.Lemmas.FloerLinks.CautisKamnitzer.Cube.RunEdges
import Canon.Lemmas.FloerLinks.Homology.SplitTowerMaps

/-!
# A layer without crossing carries a tower on

The transform of a kernel on complexes takes a tower over runs to one over the runs longer by the
layer, as it respects connecting maps and the layer carries edges to edges.

## Main results

* `FloerLinks.LayerCube.Built.flat`
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry GradedRingDiagram Diagram

open CautisKamnitzer

namespace FloerLinks.LayerCube

open StateLayers FlatResolution

attribute [local instance] fourierMukaiComplexCommShift

variable {w : Fin 2 → ℤ} {N : ℕ} (hN : 0 < N) {δ : ResolutionMaps w N}

/-- The kernel of a layer followed by a kernel. -/
abbrev convolved {b : ℕ} (hb : b ≤ N) (Q : Valued (N := N) w b)
    {c : ℕ} (R : ∀ (hn : b ≤ N) (hc : c ≤ N),
      DerivedCategory ((chartDiagram hn 2 w).prod (chartDiagram hc 2 w)).Modules) :
    Valued (N := N) w c :=
  fun ha hc => kernelComp (R hb hc) (Q ha hb)

/-- A complex isomorphic to a kernel. -/
theorem exists_complex_kernel {a b : ℕ} {ha : a ≤ N} {hb : b ≤ N}
    (K : DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules) :
    ∃ P, Nonempty (DerivedCategory.Q.obj P ≅ K) :=
  ⟨_, ⟨DerivedCategory.Q.objObjPreimageIso K⟩⟩

/-- **A layer without crossing carries a tower on.** -/
theorem Built.flat {n m : ℕ} {word : (Fin n → Bool) → List LayerStep}
    {K : Valued (N := N) w m} (h : Built hN δ n word K) (s : LayerStep) (hm : m < N)
    (R : ∀ (hn : m ≤ N) (hc : afterLayer s m ≤ N),
      DerivedCategory ((chartDiagram hn 2 w).prod (chartDiagram hc 2 w)).Modules)
    (hR : ∀ hn hc, Nonempty (layerKernel w N s m hn hc ≅ R hn hc)) :
    Built hN δ n (fun σ => word σ ++ [s]) (convolved hm.le K R) := by
  intro hm'
  let _ := wordOrder m
  let _ := wordOrder 0
  let X := chartDiagram hm.le 2 w
  let Y := chartDiagram hm'.le 2 w
  obtain ⟨B, ⟨T⟩, ⟨v⟩⟩ := h hm
  obtain ⟨e'⟩ := hR hm.le hm'.le
  obtain ⟨P, ⟨e⟩⟩ := exists_complex_kernel (layerKernel w N s m hm.le hm'.le)
  let G := (fourierMukaiComplex X Y).obj P
  let F := kernelTransform w (layerKernel w N s m hm.le hm'.le)
  let γ : DerivedCategory.Q ⋙ F ≅ G ⋙ DerivedCategory.Q := representedTransformIso X Y e
  have : NatTrans.CommShift γ.hom ℤ := commShift_representedTransformIso X Y e
  have hG : ∀ S : ShortComplex (CochainComplex X.Modules ℤ), S.ShortExact →
      (S.map G).ShortExact := fun _ hS => shortExact_map_fourierMukaiComplex X Y P hS
  let π : ∀ x, DerivedCategory.Q.obj ((T.tower.map G hG).piece x) ≅
      (pointRun hN (word x ++ [s]) (afterLayer s m)
        (lastRow_append_singleton (T.last x) s) ⟨hm'⟩)⟦-height x⟧ := fun x =>
    FloerLinks.mappedPiece F (γ.app (T.tower.piece x)) (T.pieceIso x)
      (pieceObjIso hN (T.last x) s hm hm')
  have hcomp : ∀ x y, (γ.app (T.tower.piece x)).hom ≫ (T.tower.map G hG).component x y =
      F.map (T.tower.component x y) ≫ (F.commShiftIso (1 : ℤ)).hom.app _ ≫
        (γ.app (T.tower.piece y)).hom⟦(1 : ℤ)⟧' := fun x y =>
    T.tower.map_component G hG (mapsConnectingMaps_fourierMukaiComplex X Y P) γ.hom x y
  refine ⟨G.obj B, ⟨{ tower := T.tower.map G hG
                      last := fun x => lastRow_append_singleton (T.last x) s
                      pieceIso := π
                      support := fun x y hxy => T.support x y fun h0 => hxy ?_
                      edge := fun x y hxy heq => ?_ }⟩, ⟨?_⟩⟩
  · exact (cancel_epi (γ.app (T.tower.piece x)).hom).1 ((hcomp x y).trans
      (((congrArg (fun t => F.map t ≫ _) h0).trans ((congrArg (· ≫ _) (F.map_zero _ _)).trans
        zero_comp)).trans comp_zero.symm))
  · obtain ⟨r, f, hf, hc⟩ := T.edge x y hxy heq
    refine ⟨r, appendMap hN f s, hf.append hN s, ?_⟩
    rw [← append_app hN f s hm hm']
    exact FloerLinks.mapped_eq_shiftEdge F (pieceObjIso hN (T.last x) s hm hm')
      (pieceObjIso hN (T.last y) s hm hm') (γ.app _) (γ.app _) hc (hcomp x y)
  · exact (γ.app B).symm ≪≫ F.mapIso v ≪≫
      ((fourierMukaiConvolutionObjIso (chartDiagram (Nat.zero_le N) 2 w) X Y
        (layerKernel w N s m hm.le hm'.le) (K (Nat.zero_le N) hm.le)).app _).symm ≪≫
      ((fourierMukai (chartDiagram (Nat.zero_le N) 2 w) Y).mapIso
        (((convolution (chartDiagram (Nat.zero_le N) 2 w) X Y).mapIso e').app _)).app _

end FloerLinks.LayerCube

end
