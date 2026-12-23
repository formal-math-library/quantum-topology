/-
Layers carry towers over runs on, by the induced transforms.
-/
import Canon.Lemmas.AlgebraicGeometry.CautisKamnitzer.Kh.StateEdges
import Canon.Lemmas.FloerLinks.Homology.SplitTowerMaps
import Canon.Lemmas.FloerLinks.Homology.SplitTowerSingle
import Canon.Lemmas.KhovanovStudies.CautisKamnitzer.KernelModels.RunTowers
import Canon.Lemmas.KhovanovStudies.CautisKamnitzer.KernelTransform.Transform

/-!
# Layers carry towers over runs on

The transform of a layer is induced by a functor of complexes that respects connecting maps, so a
layer without crossing carries a tower over runs on, and the map of the two resolutions of a
crossing, represented by a map of complexes, doubles it.  Hence, layer by layer, the value of the
unoriented kernel of a diagram without ends is filtered by a tower over its states.

## Main results

* `KhovanovStudies.KernelTransform.built_flat`, `built_crossing`
* `KhovanovStudies.KernelTransform.built_unorientedKernel`
-/

noncomputable section

open CategoryTheory Limits AlgebraicGeometry GradedRingDiagram Diagram Diagram.Layered

open CautisKamnitzer StateLayers FlatResolution

open FloerLinks KhovanovStudies.KernelModels

namespace KhovanovStudies.KernelTransform

variable {w : Fin 2 → ℤ} {N : ℕ} (hN : 0 < N) {δ : ResolutionMaps w N}

/-- A kernel of a layer after a kernel of a diagram. -/
abbrev followed {b : ℕ} (hb : b ≤ N) (K : KernelModels.Valued (N := N) w b) {c : ℕ}
    (R : ∀ (hn : b ≤ N) (hc : c ≤ N),
      DerivedCategory ((chartDiagram hn 2 w).prod (chartDiagram hc 2 w)).Modules) :
    KernelModels.Valued (N := N) w c :=
  fun ha hc => kernelComp (R hb hc) (K ha hb)

/-- **A layer without crossing carries a tower on.** -/
theorem built_flat {n m : ℕ} {word : (Fin n → Bool) → List LayerStep}
    {K : KernelModels.Valued (N := N) w m} (h : Built hN δ n word K) (s : LayerStep) (hm : m < N)
    (R : ∀ (hn : m ≤ N) (hc : afterLayer s m ≤ N),
      DerivedCategory ((chartDiagram hn 2 w).prod (chartDiagram hc 2 w)).Modules)
    (hR : ∀ hn hc, Nonempty (layerKernel w N s m hn hc ≅ R hn hc)) :
    Built hN δ n (fun σ => word σ ++ [s]) (followed hm.le K R) := by
  intro hm'
  let _ := wordOrder m
  let _ := wordOrder 0
  obtain ⟨B, ⟨T⟩, ⟨v⟩⟩ := h hm
  obtain ⟨e'⟩ := hR hm.le hm'.le
  let F := kernelTransform w (layerKernel w N s m hm.le hm'.le)
  let t : Induced F := representedInduced
    (DerivedCategory.Q.objObjPreimageIso (layerKernel w N s m hm.le hm'.le))
  let π : ∀ x, DerivedCategory.Q.obj ((T.tower.map t.functor t.shortExact).piece x) ≅
      (pointRun hN (word x ++ [s]) (afterLayer s m)
        (lastRow_append_singleton (T.last x) s) ⟨hm'⟩)⟦-height x⟧ := fun x =>
    mappedPiece F (t.iso.app (T.tower.piece x)) (T.pieceIso x) (pieceObjIso hN (T.last x) s hm hm')
  have hcomp : ∀ x y, (t.iso.app (T.tower.piece x)).hom ≫
      (T.tower.map t.functor t.shortExact).component x y =
        F.map (T.tower.component x y) ≫ (F.commShiftIso (1 : ℤ)).hom.app _ ≫
          (t.iso.app (T.tower.piece y)).hom⟦(1 : ℤ)⟧' := fun x y =>
    T.tower.map_component t.functor t.shortExact t.connecting t.iso.hom x y
  refine ⟨t.functor.obj B, ⟨{ tower := T.tower.map t.functor t.shortExact
                              last := fun x => lastRow_append_singleton (T.last x) s
                              pieceIso := π
                              support := fun x y hxy => T.support x y fun h0 => hxy ?_
                              edge := fun x y hxy heq => ?_ }⟩, ⟨?_⟩⟩
  · exact (cancel_epi (t.iso.app (T.tower.piece x)).hom).1 ((hcomp x y).trans
      (((congrArg (fun u => F.map u ≫ _) h0).trans ((congrArg (· ≫ _) (F.map_zero _ _)).trans
        zero_comp)).trans comp_zero.symm))
  · obtain ⟨r, f, hf, hc⟩ := T.edge x y hxy heq
    refine ⟨r, appendMap hN f s, hf.append hN s, ?_⟩
    rw [← append_app hN f s hm hm']
    exact mapped_eq_shiftEdge F (pieceObjIso hN (T.last x) s hm hm')
      (pieceObjIso hN (T.last y) s hm hm') (t.iso.app _) (t.iso.app _) hc (hcomp x y)
  · exact (t.iso.app B).symm ≪≫ F.mapIso v ≪≫
      ((fourierMukaiConvolutionObjIso (chartDiagram (Nat.zero_le N) 2 w) (chartDiagram hm.le 2 w)
        (chartDiagram hm'.le 2 w) (layerKernel w N s m hm.le hm'.le)
        (K (Nat.zero_le N) hm.le)).app _).symm ≪≫
      ((fourierMukai (chartDiagram (Nat.zero_le N) 2 w) (chartDiagram hm'.le 2 w)).mapIso
        (((convolution (chartDiagram (Nat.zero_le N) 2 w) (chartDiagram hm.le 2 w)
          (chartDiagram hm'.le 2 w)).mapIso e').app _)).app _

/-- The value at one place of a map conjugated by two isomorphisms that evaluate to given ones. -/
theorem eval_conj {I : Type*} {C : I → Type*} [∀ i, Category* (C i)] (i : I)
    {S : (∀ i, C i) ⥤ ∀ i, C i} {T : C i ⥤ C i} (ε : S ⋙ Pi.eval C i ≅ Pi.eval C i ⋙ T)
    {Y Y' Z Z' : ∀ i, C i} (r : S.obj Y ≅ Z) (r' : S.obj Y' ≅ Z') (f : Y ⟶ Y') :
    ((ε.app Y).symm ≪≫ (Pi.eval C i).mapIso r).inv ≫ T.map (f i) ≫
      ((ε.app Y').symm ≪≫ (Pi.eval C i).mapIso r').hom = (r.inv ≫ S.map f ≫ r'.hom) i :=
  (conj_of_comparison ((Pi.eval C i).mapIso r) ((Pi.eval C i).mapIso r') (ε.app Y) (ε.app Y')
    ((Pi.eval C i).map (S.map f)) _ (ε.hom.naturality f)).trans rfl

/-- The evaluation of a map carried over a resolution of a crossing. -/
theorem resolution_app {W W' : List LayerStep} {m : ℕ} {hW : lastRow afterLayer W 0 = m + 2}
    {hW' : lastRow afterLayer W' 0 = m + 2}
    (f : pointRun (w := w) hN W (m + 2) hW ⟶ pointRun hN W' (m + 2) hW') {i : ℕ} (hi : i < m + 1)
    (b e : Bool) (hm : m + 2 < N) :
    (crossingObjIso hN hW hi b e hm).inv ≫
        ((selfTransform hm.le 2 w).obj (resolutionKernel w hm.le b e ⟨i, hi⟩)).map (f ⟨hm⟩) ≫
          (crossingObjIso hN hW' hi b e hm).hom =
      appendMap hN f (.inr ((b, e), i)) ⟨hm⟩ :=
  eval_conj (C := rowModules w N (m + 2)) ⟨hm⟩ (crossingStepEvalIso w hi b e hm)
    (runIso hN hW (.inr ((b, e), i))) (runIso hN hW' (.inr ((b, e), i))) f

section Step

variable {m : ℕ} {hm : m + 2 < N} {n : ℕ} {word : (Fin n → Bool) → List LayerStep}
  {B : CochainComplex (chartDiagram hm.le 2 w).Modules ℤ}

/-- **The tower of a step that induces at the runs what a crossing does.** -/
theorem nonempty_crossingTower
    (S : DerivedStep (chartDiagram hm.le 2 w).Modules (chartDiagram hm.le 2 w).Modules)
    (i : ℕ) (b : Bool)
    (ψ₀ : ∀ {W : List LayerStep} (hW : lastRow afterLayer W 0 = m + 2),
      S.F₀.obj (pointRun (w := w) hN W (m + 2) hW ⟨hm⟩) ≅ pointRun hN (W ++ [.inr ((b, false), i)])
        (m + 2) (lastRow_append_singleton hW (.inr ((b, false), i))) ⟨hm⟩)
    (ψ₁ : ∀ {W : List LayerStep} (hW : lastRow afterLayer W 0 = m + 2),
      S.F₁.obj (pointRun (w := w) hN W (m + 2) hW ⟨hm⟩) ≅ pointRun hN (W ++ [.inr ((!b, true), i)])
        (m + 2) (lastRow_append_singleton hW (.inr ((!b, true), i))) ⟨hm⟩)
    (natural₀ : ∀ {W W' : List LayerStep} (hW : lastRow afterLayer W 0 = m + 2)
      (hW' : lastRow afterLayer W' 0 = m + 2)
      (f : pointRun (w := w) hN W (m + 2) hW ⟶ pointRun hN W' (m + 2) hW'),
      (ψ₀ hW).inv ≫ S.F₀.map (f ⟨hm⟩) ≫ (ψ₀ hW').hom = appendMap hN f (.inr ((b, false), i)) ⟨hm⟩)
    (natural₁ : ∀ {W W' : List LayerStep} (hW : lastRow afterLayer W 0 = m + 2)
      (hW' : lastRow afterLayer W' 0 = m + 2)
      (f : pointRun (w := w) hN W (m + 2) hW ⟶ pointRun hN W' (m + 2) hW'),
      (ψ₁ hW).inv ≫ S.F₁.map (f ⟨hm⟩) ≫ (ψ₁ hW').hom = appendMap hN f (.inr ((!b, true), i)) ⟨hm⟩)
    (crossing : ∀ {W : List LayerStep} (hW : lastRow afterLayer W 0 = m + 2),
      (ψ₀ hW).inv ≫ S.θ.app (pointRun (w := w) hN W (m + 2) hW ⟨hm⟩) ≫ (ψ₁ hW).hom =
        crossingMap hN δ hW i b ⟨hm⟩)
    (T : WordTower hN δ hm KernelModels.height word Adjacent B) :
    Nonempty (WordTower hN δ hm (SplitTower.stepHeight KernelModels.height)
      (Sum.elim (fun x => word x ++ [.inr ((b, false), i)])
        fun x => word x ++ [.inr ((!b, true), i)])
      (fun z z' => Adjacent ((stateSum n).symm z) ((stateSum n).symm z')) (S.step.GX.obj B)) := by
  have hlast : ∀ z, lastRow afterLayer (Sum.elim (fun x => word x ++ [.inr ((b, false), i)])
      (fun x => word x ++ [.inr ((!b, true), i)]) z) 0 = m + 2 := by
    rintro (x | x) <;> exact lastRow_append_singleton (T.last x) _
  let π : ∀ z, DerivedCategory.Q.obj ((T.tower.step S.step).piece z) ≅
      (pointRun hN (Sum.elim (fun x => word x ++ [.inr ((b, false), i)])
        (fun x => word x ++ [.inr ((!b, true), i)]) z) (m + 2) (hlast z)
          ⟨hm⟩)⟦-SplitTower.stepHeight KernelModels.height z⟧
    | .inl x => S.firstPiece T.tower (T.pieceIso x) (ψ₀ (T.last x))
    | .inr x => S.secondPiece T.tower (T.pieceIso x) (ψ₁ (T.last x))
        (show -KernelModels.height x + -1 = -(KernelModels.height x + 1) by ring)
  exact ⟨{
    tower := T.tower.step S.step
    last := hlast
    pieceIso := π
    support := by
      rintro (x | x) (y | y) hxy <;> simp only [stateSum_symm_inl, stateSum_symm_inr,
        adjacent_snoc_iff, Bool.false_eq_true, Bool.true_eq_false, false_and, true_and,
        and_false, or_false, false_or]
      · exact T.support x y fun h => hxy (S.component_first_eq_zero T.tower h)
      · by_contra hne
        exact hxy (T.tower.component_step_inl_inr_ne _ (Ne.symm hne))
      · exact hxy (T.tower.component_step_inr_inl _ x y)
      · exact T.support x y fun h => hxy (S.component_second_eq_zero T.tower h)
    edge := by
      rintro (x | x) (y | y) hxy heq <;> simp only [stateSum_symm_inl, stateSum_symm_inr,
        adjacent_snoc_iff, Bool.false_eq_true, Bool.true_eq_false, false_and, true_and,
        and_false, or_false, false_or] at hxy
      · obtain ⟨r, f, hf, hc⟩ := T.edge x y hxy heq
        exact ⟨r, appendMap hN f (.inr ((b, false), i)), hf.append hN _,
          S.component_first T.tower (T.pieceIso x) (T.pieceIso y) _ _
            (natural₀ (T.last x) (T.last y) f) hc⟩
      · obtain rfl : y = x := hxy
        refine ⟨1, crossingMap hN δ (T.last y) i b, isRunEdge_crossing hN (T.last y) i b, ?_⟩
        rw [Units.val_one, one_smul]
        exact S.component_cross T.tower (T.pieceIso y) _ _ _ (crossing (T.last y))
      · obtain ⟨r, f, hf, hc⟩ := T.edge x y hxy (by
          change -(KernelModels.height y + 1) + 1 = -(KernelModels.height x + 1) at heq
          omega)
        refine ⟨(-1 : ℤ).negOnePow * r, appendMap hN f (.inr ((!b, true), i)),
          hf.append hN _, ?_⟩
        rw [Units.val_mul]
        exact S.component_second T.tower (T.pieceIso x) (T.pieceIso y) _ _ _ _
          (natural₁ (T.last x) (T.last y) f) hc }⟩

end Step

/-- **A crossing carries a tower on.** -/
theorem built_crossing {n m : ℕ} {word : (Fin n → Bool) → List LayerStep}
    {K : KernelModels.Valued (N := N) w (m + 2)} (h : Built hN δ n word K) (hm : m + 2 < N)
    (hδ : δ.HasCrossingCones) (b : Bool) (i : Fin (m + 1)) :
    Built hN δ (n + 1)
      (fun σ => word (Fin.init σ) ++
        [.inr ((bif σ (Fin.last n) then !b else b, σ (Fin.last n)), i.val)])
      (fun ha hc => kernelComp
        (unorientedCrossingKernel w hc (crossingType false false (!b)) i) (K ha hm.le)) := by
  intro hm'
  obtain rfl : hm = hm' := rfl
  let _ := wordOrder (m + 2)
  let _ := wordOrder 0
  obtain ⟨B, ⟨T⟩, ⟨v⟩⟩ := h hm
  obtain ⟨P₀, P₁, e₀, e₁, φ, hφ⟩ := exists_complexes_map (δ m hm.le b i)
  let S := representedStep e₀ e₁ φ hφ
  obtain ⟨T'⟩ := nonempty_crossingTower hN S i.val b
    (fun hW => crossingObjIso hN hW i.2 b false hm)
    (fun hW => crossingObjIso hN hW i.2 (!b) true hm)
    (fun _ _ f => resolution_app hN f i.2 b false hm)
    (fun _ _ f => resolution_app hN f i.2 (!b) true hm)
    (fun hW => crossing_app hN hW i.2 b hm) T
  refine ⟨S.step.GX.obj B, ⟨T'.renumber (stateSum n) ?_ ?_ fun σ σ' => ?_⟩, ?_⟩
  · intro σ
    obtain ⟨τ, s, rfl⟩ : ∃ τ s, σ = Fin.snoc τ s := ⟨_, _, (Fin.snoc_init_self σ).symm⟩
    cases s <;> simp [stateSum, height_snoc]
  · intro σ
    cases hσ : σ (Fin.last n) <;> simp [stateSum, hσ]
  · simp
  · obtain ⟨c⟩ := nonempty_representedStep_iso e₀ e₁ φ hφ (hδ m hm.le b i) B
    exact ⟨c ≪≫ ((fourierMukai (chartDiagram hm.le 2 w) (chartDiagram hm.le 2 w)).obj _).mapIso v
      ≪≫ ((fourierMukaiConvolutionObjIso (chartDiagram (Nat.zero_le N) 2 w)
        (chartDiagram hm.le 2 w) (chartDiagram hm.le 2 w) _
        (K (Nat.zero_le N) hm.le)).app _).symm⟩

/-- A crossing carries a tower on, for any name of its kernel. -/
theorem built_crossing_eq {n m : ℕ} {word : (Fin n → Bool) → List LayerStep}
    {K : KernelModels.Valued (N := N) w (m + 2)} (h : Built hN δ n word K) (hm : m + 2 < N)
    (hδ : δ.HasCrossingCones) (b : Bool) (i : Fin (m + 1))
    {R : ∀ (_ : m + 2 ≤ N) (hc : m + 2 ≤ N),
      DerivedCategory ((chartDiagram hm.le 2 w).prod (chartDiagram hc 2 w)).Modules}
    (hR : ∀ hb hc, R hb hc = unorientedCrossingKernel w hc (crossingType false false (!b)) i) :
    Built hN δ (n + 1)
      (fun σ => word (Fin.init σ) ++
        [.inr ((bif σ (Fin.last n) then !b else b, σ (Fin.last n)), i.val)])
      (followed hm.le K R) := by
  obtain rfl : R = fun _ hc => unorientedCrossingKernel w hc (crossingType false false (!b)) i :=
    funext fun hb => funext (hR hb)
  exact built_crossing hN h hm hδ b i

/-- The empty diagram has one piece. -/
theorem built_nil :
    Built hN δ 0 (fun _ => [])
      (fun ha _ => (DerivedCategory.singleFunctor _ 0).obj (diagonalSheaf ha 2 w)) := by
  intro hm
  generalize hle : hm.le = h
  obtain rfl : h = Nat.zero_le N := rfl
  let _ := wordOrder 0
  obtain ⟨e⟩ := nonempty_transform_flatKernel_nil w (N := N)
  let B := DerivedCategory.Q.objPreimage (pointUnit w N)
  let π : DerivedCategory.Q.obj B ≅ pointUnit w N := DerivedCategory.Q.objObjPreimageIso _
  refine ⟨B, ⟨{ tower := SplitTower.single (Fin 0 → Bool) B
                last := fun _ => rfl
                pieceIso := fun x => π ≪≫
                  ((shiftFunctorZero' _ (-KernelModels.height x)
                    (by simp [KernelModels.height])).app _).symm
                support := fun x y h => (h (SplitTower.component_single _ B x y)).elim
                edge := fun _ _ h _ => h.choose.elim0 }⟩, ⟨π ≪≫ e.symm⟩⟩

/-- The value of no layer carries a tower. -/
theorem built_one {k : ℕ} (hk : k = 0)
    (e : (∀ (ha : k ≤ N) (hb : k ≤ N),
      DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules) =
        KernelModels.Valued (N := N) w k) :
    Built hN δ 0 (fun _ => [])
      (_root_.cast e fun ha _ => (DerivedCategory.singleFunctor _ 0).obj (diagonalSheaf ha 2 w)) := by
  subst hk
  exact built_nil hN

variable {hN} in
/-- Renaming both rows of a value keeps what it does to towers. -/
theorem built_followed_cast {n n' : ℕ} {word : (Fin n → Bool) → List LayerStep}
    {word' : (Fin n' → Bool) → List LayerStep} {a a' b b' : ℕ} (ea : a = a') (eb : b = b')
    {y : ∀ (ha : a ≤ N) (hb : b ≤ N),
      DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules}
    (hy : ∀ K : KernelModels.Valued (N := N) w a, Built hN δ n word K → ∀ ha : a < N,
      Built hN δ n' word' (followed ha.le K y))
    {K : KernelModels.Valued (N := N) w a'} (h : Built hN δ n word K) (ha : a' < N) :
    Built hN δ n' word' (followed ha.le K
      (_root_.cast (congrArg₂ (fun a b => ∀ (ha : a ≤ N) (hb : b ≤ N),
        DerivedCategory ((chartDiagram ha 2 w).prod (chartDiagram hb 2 w)).Modules) ea eb) y)) := by
  subst ea eb
  exact hy K h ha

/-- The smoothing of a crossing is the layer of its state. -/
theorem smoothing_eq_layerStep (i : ℕ) (s x y o : Bool) :
    (Sum.inr ((bif s then !!o else !o, s), i) : LayerStep) =
      layerStep i s (.inr (.inr (.inr (x, y, o)))) := by
  cases s <;> cases o <;> rfl

/-- **The tower over the states of a sequence of layers.** -/
theorem built_layersKernel (hδ : δ.HasCrossingCones) :
    ∀ (u : List Bool) (ls : List TangleLayer) (h : IsTanglePath u ls []),
      (∀ l ∈ ls, (l.cod opposite PEmpty.elim).length < N) →
        Built (m := u.length) hN δ (crossings ls) (fun σ => stateWord ls (bit σ))
          (layersKernel w (fun l _ ha₂ i => unorientedCrossingKernel (N := N) w ha₂ l i) u ls [] h)
    := by
  intro u ls
  induction ls generalizing u with
  | nil =>
    intro h _
    simp only [layersKernel, TangleDiagram.pathValue]
    exact built_one hN (congrArg List.length (h : u = [])) _
  | cons l ls ih =>
    intro h hw
    simp only [layersKernel, TangleDiagram.pathValue]
    refine Built.cast hN (congrArg List.length h.1).symm ?_
    have hm : (l.cod opposite PEmpty.elim).length < N := hw l (by simp)
    have hK := ih _ h.2 fun l' hl' => hw l' (by simp [hl'])
    simp only [dif_pos hm.le]
    obtain ⟨p, f | x | x | ⟨x, y, o⟩, q⟩ := l
    · exact f.elim
    · have e : crossings ((p, .inr (.inl x), q) :: ls) = crossings ls := by
        simp [crossings]
      refine Built.congr hN e (fun σ => ?_) (built_followed_cast
        (TangleDiagram.length_append_nil p q).symm
        (TangleDiagram.length_append_pair p q (opposite x) x).symm
        (fun K hK ha => built_flat hN hK (.inl (false, p.length)) ha _ fun hn hc =>
          ⟨eqToIso (layerKernel_cap w (Nat.le_add_right _ _) hn hc)⟩) hK hm)
      simp only [stateWord, layerStep]
      rw [stateWord_congr ls fun k hk => ?_]
      simp [bit, hk, e]
    · have e : crossings ((p, .inr (.inr (.inl x)), q) :: ls) = crossings ls := by
        simp [crossings]
      refine Built.congr hN e (fun σ => ?_) (built_followed_cast
        (TangleDiagram.length_append_pair p q x (opposite x)).symm
        (TangleDiagram.length_append_nil p q).symm
        (fun K hK ha => built_flat hN hK (.inl (true, p.length)) ha _ fun hn hc =>
          ⟨eqToIso (layerKernel_cup w (Nat.le_add_right _ _) hn hc)⟩) hK hm)
      simp only [stateWord, layerStep]
      rw [stateWord_congr ls fun k hk => ?_]
      simp [bit, hk, e]
    · have e : crossings ((p, .inr (.inr (.inr (x, y, o))), q) :: ls) = crossings ls + 1 := by
        simp [crossings]
      refine Built.congr hN e (fun σ => ?_) (built_followed_cast
        (TangleDiagram.length_append_pair p q y x).symm
        (TangleDiagram.length_append_pair p q x y).symm
        (fun K hK ha => built_crossing_eq hN hK ha hδ (!o) ⟨p.length, by omega⟩
          fun hb hc => (unorientedCrossingKernel_crossingType w hc _ _ _ _).trans
            ((congrArg (fun c => unorientedCrossingKernel w hc (crossingType false false c) _)
              (Bool.not_not o)).trans (unorientedCrossingKernel_crossingType w hc _ _ _ _)).symm) hK hm)
      simp only [stateWord, smoothing_eq_layerStep (x := x) (y := y)]
      rw [stateWord_congr ls fun k hk => ?_]
      · congr 2
        simp [bit, e, Fin.last]
      · simp [bit, hk, e, hk.trans (Nat.lt_succ_self _), Fin.init]

/-- **The tower over the states of a diagram without ends.** -/
theorem built_unorientedKernel (hδ : δ.HasCrossingCones) (D : TangleDiagram [] [])
    (hD : D.width < N) :
    Built hN δ (crossings D.1) (fun σ => stateWord D.1 (bit σ))
      (fun ha hb => unorientedKernel (u := []) w D N ha hb : KernelModels.Valued (N := N) w 0) := by
  refine built_layersKernel hN hδ [] D.1 D.2 fun l hl => lt_of_le_of_lt ?_ hD
  exact le_max_of_le_right (List.le_max_of_le (List.mem_map_of_mem hl) le_rfl)

end KhovanovStudies.KernelTransform

end
