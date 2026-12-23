import Canon.Lemmas.LatticeConjectures.WalkerWang.General.BridgeGauge
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.LinkedFamilies
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.VisitPoints

/-!
# The net of a curve as a network of its visits in time

The open vertices of the visits, on the exit and the entry of each visit, make a tower at every
root. Linked along each edge by the gauges of the two darts these towers are the operator of the
curve, and the link, read on the points in the order of time, is the identity off the first edge
and the passage of the cut on it.

## Main definitions

* `LatticeConjectures.Modular.combedLayer`: the open vertex of a visit on its exit and its entry.
* `LatticeConjectures.Modular.curveGauge`, `LatticeConjectures.Modular.timeLink`.

## Main results

* `LatticeConjectures.Modular.netOperator_eq_linkedOperator`.
* `LatticeConjectures.Modular.stackIso_inv_comp_curveLink`: the link in the order of time.
* `LatticeConjectures.Modular.timeLink_of_ne`, `LatticeConjectures.Modular.timeLink_of_tail`,
  `LatticeConjectures.Modular.timeLink_of_head`: its value.
-/

open CategoryTheory MonoidalCategory FusionTheory CombinatorialMapB

universe u

namespace LatticeConjectures

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- The adjoint of a change of an object along an equation is the change back. -/
theorem adjointHom_eqToHom {X Y : T.Obj} (h : X = Y) :
    adjointHom (eqToHom h) = eqToHom h.symm := by
  subst h
  exact adjointHom_id X

/-- Changing the outer of two layers changes their composite. -/
theorem SplitFamily.app_comp_intertwines {Xr X₁ X₂ Yr Y₁ Y₂ Zr Z₁ Z₂ : T.Obj}
    {ν : SplitFamily Xr X₁ X₂} {ν' : SplitFamily Zr Z₁ Z₂} (μ : SplitFamily Yr Y₁ Y₂) {g : Xr ⟶ Zr}
    {g₁ : X₁ ⟶ Z₁} {g₂ : X₂ ⟶ Z₂}
    (h : ∀ A B, g ▷ (A ⊗ B) ≫ ν'.app A B = ν.app A B ≫ ((g₁ ▷ A) ⊗ₘ (g₂ ▷ B))) (A B : T.Obj) :
    (g ▷ Yr) ▷ (A ⊗ B) ≫ (ν'.comp μ).app A B =
      (ν.comp μ).app A B ≫ (((g₁ ▷ Y₁) ▷ A) ⊗ₘ ((g₂ ▷ Y₂) ▷ B)) := by
  simp only [SplitFamily.comp, associator_naturality_left_assoc, Category.assoc,
    ← whisker_exchange_assoc, reassoc_of% h, tensorHom_comp_tensorHom,
    associator_inv_naturality_left]

/-- Towers of layers are carried to one another layer by layer. -/
theorem towerFamily_intertwines : ∀ {m : ℕ} {Zr Z₁ Z₂ Zr' Z₁' Z₂' : Fin m → T.Obj}
    (F : ∀ i, SplitFamily (Zr i) (Z₁ i) (Z₂ i)) (F' : ∀ i, SplitFamily (Zr' i) (Z₁' i) (Z₂' i))
    (g : ∀ i, Zr i ⟶ Zr' i) (g₁ : ∀ i, Z₁ i ⟶ Z₁' i) (g₂ : ∀ i, Z₂ i ⟶ Z₂' i),
    (∀ i A B, g i ▷ (A ⊗ B) ≫ (F' i).app A B = (F i).app A B ≫ (g₁ i ▷ A ⊗ₘ g₂ i ▷ B)) →
      ∀ A B, towerMap g ▷ (A ⊗ B) ≫ (towerFamily F').app A B =
        (towerFamily F).app A B ≫ (towerMap g₁ ▷ A ⊗ₘ towerMap g₂ ▷ B)
  | 0, _, _, _, _, _, _, F, F', _, _, _, _, A, B => by
    have key : ∀ {X Y Z : T.Obj} (G : X ⊗ (A ⊗ B) ⟶ (Y ⊗ A) ⊗ (Z ⊗ B)),
        𝟙 X ▷ (A ⊗ B) ≫ G = G ≫ (𝟙 Y ▷ A ⊗ₘ 𝟙 Z ▷ B) := fun G => by simp
    exact key ((unitFamily (T := T)).app A B)
  | m + 1, _, _, _, _, _, _, F, F', g, g₁, g₂, h, A, B => by
    have key : ∀ {X X' Y Y' : T.Obj} (a : X ⟶ X') (c : Y ⟶ Y'), (a ⊗ₘ c) = a ▷ Y ≫ X' ◁ c :=
      fun a c => tensorHom_def a c
    refine Eq.trans (congrArg (· ▷ (A ⊗ B) ≫ _) (key (g (Fin.last m))
      (towerMap fun i => g i.castSucc))) (Eq.trans ?_ (congrArg₂ (fun a c => _ ≫ (a ▷ A ⊗ₘ c ▷ B))
        (key (g₁ (Fin.last m)) (towerMap fun i => g₁ i.castSucc))
        (key (g₂ (Fin.last m)) (towerMap fun i => g₂ i.castSucc))).symm)
    exact SplitFamily.app_intertwines_trans
      (SplitFamily.app_comp_intertwines _ (h (Fin.last m)) A B)
      (SplitFamily.comp_app_intertwines _ (towerFamily_intertwines _ _ _ _ _
        fun i => h i.castSucc) A B)

/-- A tower of maps with left inverse adjoints has one. -/
theorem adjointHom_towerMap_comp : ∀ {m : ℕ} {Z Z' : Fin m → T.Obj} (f : ∀ i, Z i ⟶ Z' i),
    (∀ i, adjointHom (f i) ≫ f i = 𝟙 _) → adjointHom (towerMap f) ≫ towerMap f = 𝟙 _
  | 0, _, _, _, _ => (congrArg (· ≫ 𝟙 (𝟙_ T.Obj)) (adjointHom_id _)).trans (Category.id_comp _)
  | m + 1, _, _, f, h => by
    have key : ∀ {X X' Y Y' : T.Obj} (a : X ⟶ X') (c : Y ⟶ Y'), adjointHom a ≫ a = 𝟙 X' →
        adjointHom c ≫ c = 𝟙 Y' → adjointHom (a ⊗ₘ c) ≫ (a ⊗ₘ c) = 𝟙 (X' ⊗ Y') :=
      fun a c ha hc => by simp [LatticeConjectures.adjointHom_tensorHom, ha, hc]
    exact key _ _ (h (Fin.last m)) (adjointHom_towerMap_comp _ fun i => h i.castSucc)

namespace Modular

variable (T) {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D]
  {Γ : CombinatorialMapB D V E F} {P : Type*} (L : PlaquetteCurves Γ P)
  (b : {dir : E → D // Γ.IsBranching dir}) (lab : P → M) (B : T.Braiding) (p : P)

/-- The strings of a visit at a dart: its exit, outside, and its entry. -/
noncomputable abbrev curveObj (d : D) (i : Fin (L.visitCount p)) : T.Obj :=
  pointsObj T (pointLabel L lab) (exitWord L b.1 p d i) ⊗
    pointsObj T (pointLabel L lab) (entryWord L b.1 p d i)

/-- The open vertex of a visit on its exit and its entry. -/
noncomputable def combedLayer (r : D) (out : Bool) (i : Fin (L.visitCount p)) :
    SplitFamily (curveObj T L b lab p r i) (curveObj T L b lab p (Γ.firstLeg b.1 r) i)
      (curveObj T L b lab p (Γ.secondLeg b.1 r) i) :=
  (visitLayer L T lab B p b.1 r out i).restrict (combedVisit L b.2 i.isLt T lab B)
    (adjointHom (combedVisit L b.2 i.isLt T lab B))
    (adjointHom (combedVisit L b.2 i.isLt T lab B))

open Classical in
/-- The gauge from the visits at a dart to the bundle of its edge. -/
noncomputable def curveGauge (d : D) :
    towerObj (curveObj T L b lab p d) ⟶
      netBundle L (fun q => decide (q = p)) b.1 T lab (Γ.edge d) :=
  towerMap (Z' := fun i : Fin (L.visitCount p) => visitBundle L T lab p b.1 d i)
      (fun i => combedVisit L b.2 i.isLt T lab B) ≫
    visitShuffle L T lab B p b.1 d

open Classical in
/-- The combing of each visit at a dart. -/
noncomputable def visitCombing (d : D) (i : ℕ) :
    pointsObj T (pointLabel L lab) (exitWord L b.1 p d i ++ entryWord L b.1 p d i) ⟶
      pointsObj T (pointLabel L lab)
        (visitWords L p b.1 d i false ++ visitWords L p b.1 d i true) :=
  if hi : i < L.visitCount p then (exists_isCombing_visit b.2 hi T lab B (L := L)).choose else 0

open Classical in
/-- The link along an edge between its two darts, on the points in the order of time. -/
noncomputable def timeLink (e : E) :
    pointsObj T (pointLabel L lab) (timeWord L b.1 p (b.1 e)) ⟶
      pointsObj T (pointLabel L lab) (timeWord L b.1 p (Γ.flip (b.1 e))) :=
  timeGauge T L lab B p b.1 (b.1 e) (visitCombing T L b lab B p _) ≫
    eqToHom (congrArg (netBundle L (fun q => decide (q = p)) b.1 T lab)
      (Γ.edge_flip_apply (b.1 e)).symm) ≫
    adjointHom (timeGauge T L lab B p b.1 (Γ.flip (b.1 e)) (visitCombing T L b lab B p _))

variable {T L b lab B p}

/-- The combings of the visits are combings. -/
theorem isCombing_visitCombing : letI := B.braidedCategory
    ∀ (d : D), ∀ i < L.visitCount p,
      IsCombing (fun x => pointObj T (pointLabel L lab x)) (fun x => x.2.2.1)
        (exitWord L b.1 p d i ++ entryWord L b.1 p d i) _ (visitCombing T L b lab B p d i) := by
  let _ := B.braidedCategory
  intro d i hi
  rw [visitCombing, dif_pos hi]
  exact (exists_isCombing_visit b.2 hi T lab B (L := L)).choose_spec

/-- The gauge at a dart, read in the order of time. -/
theorem timeGauge_eq (d : D) :
    timeGauge T L lab B p b.1 d (visitCombing T L b lab B p d) =
      (stackIso (fun x => pointObj T (pointLabel L lab x))
          (fun i : Fin (L.visitCount p) => exitWord L b.1 p d i)
          fun i => entryWord L b.1 p d i).inv ≫ curveGauge T L b lab B p d := by
  refine congrArg (_ ≫ ·) (congrArg (· ≫ visitShuffle L T lab B p b.1 d)
    (congrArg (towerMap (Z' := fun i : Fin (L.visitCount p) => visitBundle L T lab p b.1 d i))
      (funext fun i => ?_)))
  rw [visitCombing, dif_pos i.isLt]
  rfl

open Classical in
/-- **The link in the order of time.** -/
theorem stackIso_inv_comp_curveLink (e : E) :
    (stackIso (fun x => pointObj T (pointLabel L lab x))
        (fun i : Fin (L.visitCount p) => exitWord L b.1 p (b.1 e) i)
        fun i => entryWord L b.1 p (b.1 e) i).inv ≫
      (curveGauge T L b lab B p (b.1 e) ≫
        eqToHom (congrArg (netBundle L (fun q => decide (q = p)) b.1 T lab)
          (Γ.edge_flip_apply (b.1 e)).symm) ≫
        adjointHom (curveGauge T L b lab B p (Γ.flip (b.1 e)))) ≫
      (stackIso (fun x => pointObj T (pointLabel L lab x))
        (fun i : Fin (L.visitCount p) => exitWord L b.1 p (Γ.flip (b.1 e)) i)
        fun i => entryWord L b.1 p (Γ.flip (b.1 e)) i).hom =
    timeLink T L b lab B p e := by
  have key : ∀ {A A' X X' N N' : T.Obj} (s : A ≅ X) (s' : A' ≅ X'),
      adjointHom s'.hom = s'.inv → ∀ (g : A ⟶ N) (q : N ⟶ N') (g' : A' ⟶ N'),
        s.inv ≫ (g ≫ q ≫ adjointHom g') ≫ s'.hom =
          (s.inv ≫ g) ≫ q ≫ adjointHom (s'.inv ≫ g') := by
    intro A A' X X' N N' s s' hs g q g'
    rw [adjointHom_comp, ← hs, adjointHom_adjointHom]
    simp
  simp only [timeLink, timeGauge_eq]
  exact key _ _ (adjointHom_stackIso_hom _ _ _) _ _ _

variable [instE : DecidableEq E]

omit instE in
open Classical in
/-- Off the first edge the link is the identity. -/
theorem timeLink_of_ne {e : E} (he : e ≠ Γ.edge (L.start p).1) :
    ∃ h : timeWord L b.1 p (b.1 e) = timeWord L b.1 p (Γ.flip (b.1 e)),
      timeLink T L b lab B p e = eqToHom (congrArg (pointsObj T (pointLabel L lab)) h) :=
  timeGauge_comp_adjointHom_of_ne B isCombing_visitCombing (Γ.edge_flip_apply _).symm
    (by rwa [b.2.1])

open Classical in
/-- On the first edge, where the last exit is at the tail, the link takes the cut to the back. -/
theorem timeLink_of_tail {e : E} (he : b.1 e = Γ.flip (L.start p).1) :
    letI := B.braidedCategory
    ∃ (h : timeWord L b.1 p (b.1 e) = edgePoint L b.1 (L.start p) ::
        crossWord L b.1 p (Γ.edge (L.start p).1) (L.visitCount p))
      (h' : crossWord L b.1 p (Γ.edge (L.start p).1) (L.visitCount p) ++
        [edgePoint L b.1 (L.start p)] = timeWord L b.1 p (Γ.flip (b.1 e))),
      timeLink T L b lab B p e =
        eqToHom (congrArg (pointsObj T (pointLabel L lab)) h) ≫
          passFront (fun x => pointObj T (pointLabel L lab x))
            (L.isHigher b (edgePoint L b.1 (L.start p))) _ _ ≫
          eqToHom (congrArg (pointsObj T (pointLabel L lab)) h') := by
  obtain rfl : instE = fun a c => Classical.propDecidable (a = c) := Subsingleton.elim _ _
  obtain ⟨h, h', k⟩ := timeGauge_comp_adjointHom_of_start B
    (isCombing_visitCombing (T := T) (L := L) (b := b) (lab := lab) (B := B) (p := p))
  unfold timeLink
  have key : ∀ (d d' : D) (_ : d = Γ.flip (L.start p).1) (_ : d' = (L.start p).1)
      (hh : Γ.edge d = Γ.edge d'),
      letI := B.braidedCategory
      ∃ (h : timeWord L b.1 p d = edgePoint L b.1 (L.start p) ::
          crossWord L b.1 p (Γ.edge (L.start p).1) (L.visitCount p))
        (h' : crossWord L b.1 p (Γ.edge (L.start p).1) (L.visitCount p) ++
          [edgePoint L b.1 (L.start p)] = timeWord L b.1 p d'),
        timeGauge T L lab B p b.1 d (visitCombing T L b lab B p _) ≫
            eqToHom (congrArg (netBundle L (fun q => decide (q = p)) b.1 T lab) hh) ≫
            adjointHom (timeGauge T L lab B p b.1 d' (visitCombing T L b lab B p _)) =
          eqToHom (congrArg (pointsObj T (pointLabel L lab)) h) ≫
            passFront (fun x => pointObj T (pointLabel L lab x))
              (L.isHigher b (edgePoint L b.1 (L.start p))) _ _ ≫
            eqToHom (congrArg (pointsObj T (pointLabel L lab)) h') := by
    rintro _ _ rfl rfl _
    exact ⟨h, h', k⟩
  exact key _ _ he (by rw [he, Γ.flip_flip]) (Γ.edge_flip_apply _).symm

open Classical in
/-- On the first edge, where the start is at the tail, the link takes the cut to the front. -/
theorem timeLink_of_head {e : E} (he : b.1 e = (L.start p).1) :
    letI := B.braidedCategory
    ∃ (h : timeWord L b.1 p (Γ.flip (b.1 e)) = edgePoint L b.1 (L.start p) ::
        crossWord L b.1 p (Γ.edge (L.start p).1) (L.visitCount p))
      (h' : crossWord L b.1 p (Γ.edge (L.start p).1) (L.visitCount p) ++
        [edgePoint L b.1 (L.start p)] = timeWord L b.1 p (b.1 e)),
      timeLink T L b lab B p e =
        adjointHom (eqToHom (congrArg (pointsObj T (pointLabel L lab)) h) ≫
          passFront (fun x => pointObj T (pointLabel L lab x))
            (L.isHigher b (edgePoint L b.1 (L.start p))) _ _ ≫
          eqToHom (congrArg (pointsObj T (pointLabel L lab)) h')) := by
  obtain rfl : instE = fun a c => Classical.propDecidable (a = c) := Subsingleton.elim _ _
  obtain ⟨h, h', k⟩ := timeGauge_comp_adjointHom_of_start B
    (isCombing_visitCombing (T := T) (L := L) (b := b) (lab := lab) (B := B) (p := p))
  unfold timeLink
  have key : ∀ (d d' : D) (_ : d = (L.start p).1) (_ : d' = Γ.flip (L.start p).1)
      (hh : Γ.edge d = Γ.edge d'),
      letI := B.braidedCategory
      ∃ (h : timeWord L b.1 p d' = edgePoint L b.1 (L.start p) ::
          crossWord L b.1 p (Γ.edge (L.start p).1) (L.visitCount p))
        (h' : crossWord L b.1 p (Γ.edge (L.start p).1) (L.visitCount p) ++
          [edgePoint L b.1 (L.start p)] = timeWord L b.1 p d),
        timeGauge T L lab B p b.1 d (visitCombing T L b lab B p _) ≫
            eqToHom (congrArg (netBundle L (fun q => decide (q = p)) b.1 T lab) hh) ≫
            adjointHom (timeGauge T L lab B p b.1 d' (visitCombing T L b lab B p _)) =
          adjointHom (eqToHom (congrArg (pointsObj T (pointLabel L lab)) h) ≫
            passFront (fun x => pointObj T (pointLabel L lab x))
              (L.isHigher b (edgePoint L b.1 (L.start p))) _ _ ≫
            eqToHom (congrArg (pointsObj T (pointLabel L lab)) h')) := by
    rintro _ _ rfl rfl _
    refine ⟨h, h', ?_⟩
    rw [← k]
    simp only [adjointHom_comp, adjointHom_adjointHom, adjointHom_eqToHom, Category.assoc]
  exact key _ _ he (by rw [he]) (Γ.edge_flip_apply _).symm

variable [DecidableEq V] [Fintype V] [Fintype E] (hΓ : Γ.IsTrivalent)
include hΓ

open Classical in
/-- **The net of a curve as a network of its visits.** -/
theorem netOperator_eq_linkedOperator :
    netOperator L (fun q => decide (q = p)) lab B b =
      linkedOperator Γ b (fun d => towerObj (curveObj T L b lab p d))
        (fun r => if b.1 (Γ.edge r) = r
          then (towerFamily (combedLayer T L b lab B p r true)).mirror.kernel
          else (towerFamily (combedLayer T L b lab B p r false)).kernel)
        (fun e => junctionMap (curveGauge T L b lab B p (b.1 e) ≫
          eqToHom (congrArg (netBundle L (fun q => decide (q = p)) b.1 T lab)
            (Γ.edge_flip_apply (b.1 e)).symm) ≫
          adjointHom (curveGauge T L b lab B p (Γ.flip (b.1 e))))) := by
  refine (linkedOperator_eq_networkOperator_of_intertwines hΓ
    (fun r => towerFamily (combedLayer T L b lab B p r (decide (b.1 (Γ.edge r) = r))))
    (fun r => netFamily L (fun q => decide (q = p)) b.1 lab B r (decide (b.1 (Γ.edge r) = r)))
    (curveGauge T L b lab B p) (fun d => ?_) (fun r _ => ?_) (fun r _ => ?_)
    (fun r hr A A' => ?_) fun e x x' => rfl).symm
  · rw [curveGauge, adjointHom_comp, Category.assoc,
      reassoc_of% adjointHom_towerMap_comp _ fun i => (combedVisit_unitary L b.2 i.isLt T lab B).2]
    exact (visitShuffle_unitary lab B p b.1 d).2
  · by_cases h : b.1 (Γ.edge r) = r <;> simp [h]
  · by_cases h : b.1 (Γ.edge r) = r <;> simp [netKernels, h]
  · refine SplitFamily.app_intertwines_trans (towerFamily_intertwines _ _ _ _ _
      (fun i A A' => ?_) A A')
      (netFamily_visitShuffle lab B p b.2 hr decide_eq_true_iff.symm A A')
    simp only [combedLayer, SplitFamily.restrict, Category.assoc, tensorHom_comp_tensorHom,
      ← comp_whiskerRight, (combedVisit_unitary L b.2 i.isLt T lab B).2]
    simp

end Modular

end LatticeConjectures
