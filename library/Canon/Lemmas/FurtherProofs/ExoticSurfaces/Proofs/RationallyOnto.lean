/-
Surfaces that Khovanov maps tell apart stay apart above a cobordism that is rationally onto.
-/
import Canon.Lasagna.KhovanovTheory.Proofs.Split.SideTracks
import Canon.Lemmas.FurtherProofs.ExoticSurfaces.Proofs.RecordValues

/-!
# Surfaces above a cobordism that is rationally onto

A cobordism is rationally onto if each cycle of its upper record has a multiple to which a cycle of
the lower record is carried.  Two surfaces that continue such a cobordism and are told apart by
their maps to the homology of the empty link are still told apart with the cobordism below them.

## Main definitions and results

* `FurtherProofs.ExoticSurfaces.IsRationallyOnto`;
* `FurtherProofs.ExoticSurfaces.homologyMap_ne_of_stack`.
-/

open BarNatan CategoryTheory ClarkMorrisonWalker Lasagna
open Canon.LinkHomology (khovanovDifferential)
open TopologicalFour.BallSurfaces
open scoped Manifold

noncomputable section

namespace FurtherProofs.ExoticSurfaces

/-- Chain maps that agree on the cycles up to a factor do so on homology. -/
theorem homologyMap_eq_smul {K L : CochainComplex (ModuleCat.{0} ℤ) ℤ} {φ φ' : K ⟶ L} {η r : ℤ}
    (h : ∀ y, K.d r (r + 1) y = 0 → φ.f r y = η • φ'.f r y) :
    HomologicalComplex.homologyMap φ r = η • HomologicalComplex.homologyMap φ' r := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  obtain ⟨z, rfl⟩ := homologyπ_surjective r x
  have hπ : ∀ χ : K ⟶ L, HomologicalComplex.homologyMap χ r (K.homologyπ r z) =
      L.homologyπ r (HomologicalComplex.cyclesMap χ r z) := fun χ =>
    congr($(HomologicalComplex.homologyπ_naturality χ r).hom z)
  have hi : ∀ χ : K ⟶ L, L.iCycles r (HomologicalComplex.cyclesMap χ r z) =
      χ.f r (K.iCycles r z) := fun χ => congr($(HomologicalComplex.cyclesMap_i χ r).hom z)
  refine (hπ φ).trans (Eq.trans ?_ (congrArg (η • ·) (hπ φ').symm))
  rw [← map_zsmul]
  refine congrArg _ (iCycles_injective r ?_)
  rw [map_zsmul, hi, hi]
  exact h _ (d_iCycles z)

variable (so : ∀ Z : OrientedTangleDiagram [], LinearOrder (Fin Z.numCrossings → Bool))
  {X X' : DrawnRecord}

/-- **A cobordism is rationally onto** if each cycle of the upper record has a multiple, by a number
that is not zero, to which a cycle of the lower record is carried. -/
def IsRationallyOnto (S : Knot.LinkCobordism X.link X'.link) : Prop :=
  ∀ {r : ℤ} {v : (X'.diagram.chainsOver ℤ (so X'.diagram)).X r},
    (X'.diagram.chainsOver ℤ (so X'.diagram)).d r (r + 1) v = 0 →
    ∃ (n : ℤ) (x : (X.diagram.chainsOver ℤ (so X.diagram)).X r), n ≠ 0 ∧
      (X.diagram.chainsOver ℤ (so X.diagram)).d r (r + 1) x = 0 ∧ IsValueAt so S x (n • v)

variable {so}

/-- Without crossings all chains have degree zero. -/
theorem eq_zero_of_numCrossings_eq_zero (hX : X.diagram.numCrossings = 0) {r : ℤ} (hr : r ≠ 0)
    (a : (X.diagram.chainsOver ℤ (so X.diagram)).X r) : a = 0 := by
  have hE : IsEmpty (Fin (X.diagram.toCode.1.toLinkDiagram X.diagram.toCode.2).numCrossings) := by
    rw [show (X.diagram.toCode.1.toLinkDiagram X.diagram.toCode.2).numCrossings = 0 from hX]
    infer_instance
  refine recordChains_injective r (Eq.trans (funext fun g => ?_) (map_zero _).symm)
  refine recordChains_mem r a g fun h => hr (h.symm.trans ?_)
  show ((g.state.card : ℕ) : ℤ) - _ = 0
  rw [Canon.LinkDiagram.numNegative, Finset.eq_empty_of_isEmpty g.state,
    Finset.eq_empty_of_isEmpty (Finset.filter _ _)]
  rfl

/-- Without crossings, chains that agree up to sign and boundaries agree up to sign. -/
theorem eq_or_eq_neg_of_agreeUpToSign (hX : X.diagram.numCrossings = 0) {r : ℤ}
    {a b : (X.diagram.chainsOver ℤ (so X.diagram)).X r}
    (h : AgreeUpToSign (D := X.frame.drawnDiagram.diagram) (recordChains so X r a)
      (recordChains so X r b)) : a = b ∨ a = -b := by
  have hE : IsEmpty (Fin (X.diagram.toCode.1.toLinkDiagram X.diagram.toCode.2).numCrossings) := by
    rw [show (X.diagram.toCode.1.toLinkDiagram X.diagram.toCode.2).numCrossings = 0 from hX]
    infer_instance
  obtain ⟨ε, w, hw⟩ := h
  rw [← map_zsmul, ← map_sub] at hw
  have e := sub_eq_zero.1 (recordChains_injective r ((hw.symm.trans (LinearMap.congr_fun
    (khovanovDifferential_eq_zero _) w)).trans (map_zero _).symm))
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact .inl (by simpa using e)
  · exact .inr (by simpa using e)

/-- A track can be cancelled. -/
theorem isotopicB_of_stack {n₀ n₁ n₂ : ℕ} {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₀}
    {L₁ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₁}
    {L₂ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n₂} {T : Knot.LinkCobordism L₀ L₁}
    (hT : T.IsTrack) {S S' : Knot.LinkCobordism L₁ L₂} (h : (T.stack S).IsotopicB (T.stack S')) :
    S.IsotopicB S' := by
  have hc := hT.reverse.isotopicB_stack_reverse
  rw [Knot.LinkCobordism.reverse_reverse] at hc
  have key : ∀ S : Knot.LinkCobordism L₁ L₂, S.IsotopicB (T.reverse.stack (T.stack S)) := fun S =>
    ((Knot.LinkCobordism.isotopic_cylinder_stack S).comp (hc.stack_left S)).comp
      (Knot.LinkCobordism.isotopic_stack_assoc _ _ _)
  exact ((key S).comp (h.stack_right _)).comp (key S').symm

variable {K J : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
  {E : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0} {P : DiagramChoice K} {Q : DiagramChoice J}
  {P₀ : DiagramChoice E} {W : Knot.LinkCobordism K J}
  {W' : Knot.LinkCobordism P.frame.link Q.frame.link} {D D' : Knot.LinkCobordism J E}
  {m m' : Movie P.diagram P₀.diagram} {μ μ' : Movie Q.diagram P₀.diagram}

/-- The chosen diagrams of the empty link have no crossings. -/
theorem numCrossings_eq_zero_of_isEmpty (P₀ : DiagramChoice E) : P₀.diagram.numCrossings = 0 := by
  by_contra hc
  have h : P₀.frame.n = 0 := (Fin.equiv_iff_eq.1 ⟨P₀.components⟩).symm
  exact Fin.elim0 (Fin.cast h (P₀.frame.comp (⟨0, Nat.pos_of_ne_zero hc⟩, 0)))

/-- A movie of a stack carries a cycle as one of the upper part does what the lower makes of it. -/
theorem map_eq_or_eq_neg (hW : (P.track.stack W').IsotopicB (W.stack Q.track))
    (hm : IsPresentedBy P P₀ (W.stack D) m) (hμ : IsPresentedBy Q P₀ D μ) {r : ℤ}
    {x : (P.diagram.chainsOver ℤ (so P.diagram)).X r}
    (hx : (P.diagram.chainsOver ℤ (so P.diagram)).d r (r + 1) x = 0)
    {v : (Q.diagram.chainsOver ℤ (so Q.diagram)).X r}
    (hv : (Q.diagram.chainsOver ℤ (so Q.diagram)).d r (r + 1) v = 0)
    (h : IsValueAt so (X := ⟨P.diagram, P.frame, P.showsFrame⟩)
      (X' := ⟨Q.diagram, Q.frame, Q.showsFrame⟩) W' x v) :
    (OrientedTangleDiagram.mapOver ℤ (so _) (so _) (m.map so)).f r x =
        (OrientedTangleDiagram.mapOver ℤ (so _) (so _) (μ.map so)).f r v ∨
      (OrientedTangleDiagram.mapOver ℤ (so _) (so _) (m.map so)).f r x =
        -(OrientedTangleDiagram.mapOver ℤ (so _) (so _) (μ.map so)).f r v := by
  obtain ⟨J, S, -, hS, hiso⟩ := hm
  obtain ⟨J', S', -, hS', hiso'⟩ := hμ
  have hP : P.track.IsTrack := ⟨_, P.isotopy, Knot.Link.Isotopy.isTrackOf_track _ _ _⟩
  have e : S.IsotopicB (W'.stack S') := isotopicB_of_stack hP <|
    (((hiso.comp (Knot.LinkCobordism.isotopic_stack_assoc _ _ _)).comp
      (hiso'.symm.stack_right W)).comp (Knot.LinkCobordism.isotopic_stack_assoc _ _ _).symm).comp
        ((hW.symm.stack_left S').comp (Knot.LinkCobordism.isotopic_stack_assoc _ _ _))
  have h₁ := isValueAt_movie (so := so) (X := ⟨P.diagram, P.frame, P.showsFrame⟩)
    (X' := ⟨P₀.diagram, P₀.frame, P₀.showsFrame⟩) hS hx
  have h₂ := isValueAt_movie (so := so) (X := ⟨Q.diagram, Q.frame, Q.showsFrame⟩)
    (X' := ⟨P₀.diagram, P₀.frame, P₀.showsFrame⟩) hS' hv
  exact eq_or_eq_neg_of_agreeUpToSign (X := ⟨P₀.diagram, P₀.frame, P₀.showsFrame⟩)
    (numCrossings_eq_zero_of_isEmpty P₀) (h₁.unique ((h.stack h₂).of_isotopicB e.symm) hx)

/-- Movies that act on the cycles alike up to one sign have maps that agree up to this sign. -/
theorem homologyMap_eq_of_map_eq {X Y : OrientedTangleDiagram []} {m m' : Movie X Y} {η : ℤ}
    (h : ∀ {r : ℤ} (v : (X.chainsOver ℤ (so X)).X r), (X.chainsOver ℤ (so X)).d r (r + 1) v = 0 →
      (OrientedTangleDiagram.mapOver ℤ (so X) (so Y) (m.map so)).f r v =
        η • (OrientedTangleDiagram.mapOver ℤ (so X) (so Y) (m'.map so)).f r v) (i : ℤ) :
    m.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i =
      η • m'.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i := by
  refine homologyMap_eq_smul (φ := (chainSum.mapHomologicalComplex _).map (m.map so).hom)
    (φ' := (chainSum.mapHomologicalComplex _).map (m'.map so).hom) fun y hy =>
      (integralEquiv _ i).injective ?_
  exact (integralEquiv_map (m.map so) i y).trans ((h _ ((integralEquiv_d i (i + 1) y).symm.trans
    ((congrArg _ hy).trans (map_zero _)))).trans ((congrArg (η • ·) (integralEquiv_map (m'.map so) i
      y).symm).trans (map_zsmul (integralEquiv _ i) η _).symm))

/-- Cycles of which movies of the stacks make the same, up to one sign, are also taken alike by
movies of the upper parts, up to signs. -/
theorem exists_d_eq_of_homologyMap_eq {X Y : OrientedTangleDiagram []} {m m' : Movie X Y} {η : ℤ}
    (h : ∀ i : ℤ, m.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i =
      η • m'.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i) {r : ℤ}
    {x : (X.chainsOver ℤ (so X)).X r} (hx : (X.chainsOver ℤ (so X)).d r (r + 1) x = 0) :
    ∃ w, (Y.chainsOver ℤ (so Y)).d (r - 1) r w =
      (OrientedTangleDiagram.mapOver ℤ (so X) (so Y) (m.map so)).f r x -
        η • (OrientedTangleDiagram.mapOver ℤ (so X) (so Y) (m'.map so)).f r x := by
  obtain ⟨y, rfl⟩ := (integralEquiv _ r).surjective x
  have hy : (tqftComplex ((toKob 0).obj (khovanovBracket X Fin.instLinearOrder (so X)))).d r (r + 1)
      y = 0 := (integralEquiv _ (r + 1)).injective
    ((integralEquiv_d r (r + 1) y).trans (hx.trans (map_zero _).symm))
  obtain ⟨w, hw⟩ := exists_d_eq_sub_of_homologyMap_eq
    (φ := (chainSum.mapHomologicalComplex _).map (m.map so).hom)
    (φ' := (chainSum.mapHomologicalComplex _).map (m'.map so).hom) (sub_add_cancel r 1)
    (fun x => congr($(h r).hom x)) hy
  refine ⟨integralEquiv _ (r - 1) w, (integralEquiv_d (r - 1) r w).symm.trans
    ((congrArg _ hw).trans ((map_sub (integralEquiv _ r) _ _).trans (congrArg₂ (· - ·)
      (integralEquiv_map (m.map so) r y) ((map_zsmul (integralEquiv _ r) η _).trans
        (congrArg (η • ·) (integralEquiv_map (m'.map so) r y))))))⟩

/-- The chains of a record have no torsion. -/
theorem eq_of_zsmul_eq {r n : ℤ} (hn : n ≠ 0) {a b : (X.diagram.chainsOver ℤ (so X.diagram)).X r}
    (h : n • a = n • b) : a = b := by
  refine recordChains_injective r (funext fun g => ?_)
  have e := congrFun (congrArg (recordChains so X r) h) g
  rw [map_zsmul, map_zsmul] at e
  exact mul_left_cancel₀ hn e

/-- Signs pass through an equation. -/
theorem eq_or_eq_neg_of_signs {M : Type*} [AddCommGroup M] {p q a b : M} {t : ℤˣ}
    (h : p = a ∨ p = -a) (h' : q = b ∨ q = -b) (e : p = (t : ℤ) • q) : a = b ∨ a = -b := by
  rcases Int.units_eq_one_or t with rfl | rfl <;> rcases h with rfl | rfl <;>
    rcases h' with rfl | rfl <;> simp_all [neg_eq_iff_eq_neg]

/-- **Surfaces above a cobordism that is rationally onto.**  Let `W` be rationally onto between
chosen diagrams.  If movies tell apart two surfaces `D` and `D'` that continue `W`, then all movies
tell the stacks apart. -/
theorem homologyMap_ne_of_stack (hW : (P.track.stack W').IsotopicB (W.stack Q.track))
    (honto : IsRationallyOnto so (X := ⟨P.diagram, P.frame, P.showsFrame⟩)
      (X' := ⟨Q.diagram, Q.frame, Q.showsFrame⟩) W')
    (hμ : IsPresentedBy Q P₀ D μ) (hμ' : IsPresentedBy Q P₀ D' μ')
    (hne : (∃ i : ℤ, μ.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i ≠
        μ'.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i) ∧
      ∃ i : ℤ, μ.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i ≠
        -μ'.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i)
    (hm : IsPresentedBy P P₀ (W.stack D) m) (hm' : IsPresentedBy P P₀ (W.stack D') m') :
    (∃ i : ℤ, m.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i ≠
        m'.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i) ∧
      ∃ i : ℤ, m.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i ≠
        -m'.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i := by
  have h0 := numCrossings_eq_zero_of_isEmpty P₀
  have hzero : ∀ {r : ℤ}, r ≠ 0 → ∀ a : (P₀.diagram.chainsOver ℤ (so P₀.diagram)).X r, a = 0 :=
    fun hr => eq_zero_of_numCrossings_eq_zero (X := ⟨P₀.diagram, P₀.frame, P₀.showsFrame⟩) h0 hr
  set U := fun r => ((OrientedTangleDiagram.mapOver ℤ (so _) (so _) (μ.map so)).f r).hom
  set U' := fun r => ((OrientedTangleDiagram.mapOver ℤ (so _) (so _) (μ'.map so)).f r).hom
  have key (t : ℤˣ) : ¬ ∀ i : ℤ,
      m.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i = (t : ℤ) •
        m'.homologyMap (khovanovTQFT ⋙ inducedFunctor GradedModuleCatB.carrier) so i := fun h => by
    have hall : ∀ {r : ℤ} (v : (Q.diagram.chainsOver ℤ (so Q.diagram)).X r),
        (Q.diagram.chainsOver ℤ (so Q.diagram)).d r (r + 1) v = 0 →
          U r v = U' r v ∨ U r v = -U' r v := fun {r} v hv => by
      obtain ⟨n, x, hn, hx, hval⟩ := honto hv
      have hnv : (Q.diagram.chainsOver ℤ (so Q.diagram)).d r (r + 1) (n • v) = 0 := by
        rw [map_zsmul, hv, zsmul_zero]
      obtain ⟨w, hw⟩ := exists_d_eq_of_homologyMap_eq h hx
      have hw0 : (P₀.diagram.chainsOver ℤ (so P₀.diagram)).d (r - 1) r w = 0 := by
        by_cases hr : r = 0
        · rw [hzero (r := r - 1) (by omega) w, map_zero]
        · exact hzero hr _
      have e := sub_eq_zero.1 (hw.symm.trans hw0)
      have e₁ := map_eq_or_eq_neg hW hm hμ hx hnv hval
      have e₂ := map_eq_or_eq_neg hW hm' hμ' hx hnv hval
      have e₃ : U r (n • v) = U' r (n • v) ∨ U r (n • v) = -U' r (n • v) :=
        eq_or_eq_neg_of_signs e₁ e₂ e
      rw [map_zsmul, map_zsmul] at e₃
      exact e₃.imp (eq_of_zsmul_eq (X := ⟨P₀.diagram, P₀.frame, P₀.showsFrame⟩) hn) fun e =>
        eq_of_zsmul_eq (X := ⟨P₀.diagram, P₀.frame, P₀.showsFrame⟩) hn
          (e.trans (zsmul_neg _ n).symm)
    obtain ⟨r, v, hv, hvne⟩ : ∃ (r : ℤ) (v : (Q.diagram.chainsOver ℤ (so Q.diagram)).X r),
        (Q.diagram.chainsOver ℤ (so Q.diagram)).d r (r + 1) v = 0 ∧ U r v ≠ U' r v := by
      by_contra hc
      push Not at hc
      obtain ⟨i, hi⟩ := hne.1
      exact hi ((homologyMap_eq_of_map_eq (η := 1) (fun v hv =>
        (hc _ v hv).trans (one_zsmul _).symm) i).trans (one_smul _ _))
    obtain ⟨r', v', hv', hvne'⟩ : ∃ (r : ℤ) (v : (Q.diagram.chainsOver ℤ (so Q.diagram)).X r),
        (Q.diagram.chainsOver ℤ (so Q.diagram)).d r (r + 1) v = 0 ∧ U r v ≠ -U' r v := by
      by_contra hc
      push Not at hc
      obtain ⟨i, hi⟩ := hne.2
      exact hi ((homologyMap_eq_of_map_eq (η := -1) (fun v hv =>
        (hc _ v hv).trans (neg_one_zsmul _).symm) i).trans (by rw [neg_smul, one_smul]))
    obtain rfl : r = 0 := by_contra fun hr => hvne ((hzero hr _).trans (hzero hr _).symm)
    obtain rfl : r' = 0 := by_contra fun hr => hvne' ((hzero hr _).trans (hzero hr _).symm)
    have e := (hall v hv).resolve_left hvne
    have e' := (hall v' hv').resolve_right hvne'
    have hadd := hall (v + v') (by rw [map_add, hv, hv', add_zero])
    rw [map_add, map_add, e, e'] at hadd
    rcases hadd with h | h
    · exact hvne (e.trans (add_right_cancel h))
    · rw [neg_add] at h
      exact hvne' (e'.trans (add_left_cancel h))
  refine ⟨by_contra fun h => key 1 fun i => ?_, by_contra fun h => key (-1) fun i => ?_⟩
  · rw [not_exists_not.1 h i, Units.val_one, one_smul]
  · rw [not_exists_not.1 h i, Units.val_neg, Units.val_one, neg_smul, one_smul]

end FurtherProofs.ExoticSurfaces

end
