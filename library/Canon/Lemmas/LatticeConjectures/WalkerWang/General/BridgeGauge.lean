import Canon.Lemmas.LatticeConjectures.WalkerWang.General.EdgeCombing
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.TowerCombing
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.VisitUnion

/-!
# The gauge of a curve at the two ends of an edge

Combed visits followed by their interleaving comb the points of a curve at a dart, in the order of
time, into the bundle of its edge. So along an edge the gauge of one dart followed by the adjoint
of that of the other is the identity off the first edge and the passage of the cut on it.

## Main definitions

* `LatticeConjectures.Modular.timeGauge`: the gauge at a dart.

## Main results

* `LatticeConjectures.Modular.exists_isCombing_timeGauge`.
* `LatticeConjectures.Modular.timeGauge_comp_adjointHom_of_ne`: off the first edge.
* `LatticeConjectures.Modular.timeGauge_comp_adjointHom_of_start`: on it.
-/

open CategoryTheory MonoidalCategory FusionTheory CombinatorialMapB Functor.LaxMonoidal

universe u

namespace LatticeConjectures

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- Reading a tower of words as one word is unitary. -/
theorem adjointHom_stackIso_hom {α : Type*} (obj : α → T.Obj) : ∀ {m : ℕ} (v w : Fin m → List α),
    adjointHom (stackIso obj v w).hom = (stackIso obj v w).inv
  | 0, _, _ => adjointHom_id _
  | m + 1, v, w => by
    have key : ∀ {X X' Y Y' Z : T.Obj} (a : X ≅ X') (r : Y ≅ Y') (q : X' ⊗ Y' ≅ Z),
        adjointHom a.hom = a.inv → adjointHom r.hom = r.inv → adjointHom q.hom = q.inv →
          adjointHom ((a ⊗ᵢ r) ≪≫ q).hom = ((a ⊗ᵢ r) ≪≫ q).inv := fun a r q ha hr hq => by
      simp [adjointHom_comp, LatticeConjectures.adjointHom_tensorHom, ha, hr, hq]
    exact key _ _ _ (Modular.adjointHom_appendIso_inv obj _ _)
      (adjointHom_stackIso_hom obj (fun i => v i.castSucc) fun i => w i.castSucc)
      (Modular.adjointHom_appendIso_inv obj _ _)

namespace Modular

open Classical in
variable (T) {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D]
  {Γ : CombinatorialMapB D V E F} {P : Type*} (L : PlaquetteCurves Γ P) (lab : P → M)
  (B : T.Braiding) in
/-- The gauge at a dart: combed visits, interleaved. -/
noncomputable def timeGauge (p : P) (dir : E → D) (d : D)
    (c : ∀ i : ℕ, pointsObj T (pointLabel L lab)
        (exitWord L dir p d i ++ entryWord L dir p d i) ⟶
      pointsObj T (pointLabel L lab)
        (visitWords L p dir d i false ++ visitWords L p dir d i true)) :
    pointsObj T (pointLabel L lab) (timeWord L dir p d) ⟶
      netBundle L (fun q => decide (q = p)) dir T lab (Γ.edge d) :=
  (stackIso (fun x => pointObj T (pointLabel L lab x))
      (fun i : Fin (L.visitCount p) => exitWord L dir p d i)
      fun i => entryWord L dir p d i).inv ≫
    towerMap (Z' := fun i : Fin (L.visitCount p) => visitBundle L T lab p dir d i)
      (fun i : Fin (L.visitCount p) =>
        (appendIso _ (exitWord L dir p d i) (entryWord L dir p d i)).inv ≫ c i ≫
          (appendIso _ (visitWords L p dir d i false) (visitWords L p dir d i true)).hom) ≫
    visitShuffle L T lab B p dir d

section

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D]
  {Γ : CombinatorialMapB D V E F} {P : Type*} {L : PlaquetteCurves Γ P} {lab : P → M}
  (B : T.Braiding) {p : P}

open Classical in
/-- The gauge at a dart is a combing of its points into the bundle of its edge. -/
theorem exists_isCombing_timeGauge (dir : E → D) (d : D)
    (c : ∀ i : ℕ, pointsObj T (pointLabel L lab)
        (exitWord L dir p d i ++ entryWord L dir p d i) ⟶
      pointsObj T (pointLabel L lab) (visitWords L p dir d i false ++ visitWords L p dir d i true))
    (hc : letI := B.braidedCategory; ∀ i < L.visitCount p,
      IsCombing (fun x => pointObj T (pointLabel L lab x)) (fun x => x.2.2.1)
        (exitWord L dir p d i ++ entryWord L dir p d i) _ (c i)) :
    letI := B.braidedCategory
    ∃ G : pointsObj T (pointLabel L lab) (timeWord L dir p d) ⟶
        pointsObj T (pointLabel L lab)
          (bundleWord L (fun q => decide (q = p)) dir (Γ.edge d) false ++
          bundleWord L (fun q => decide (q = p)) dir (Γ.edge d) true),
      IsCombing (fun x => pointObj T (pointLabel L lab x)) (fun x => x.2.2.1)
          (timeWord L dir p d) _ G ∧
        timeGauge T L lab B p dir d c = G ≫ (appendIso _ _ _).hom := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  have hall : belowWords (bundleWord L (fun q => decide (q = p)) dir (Γ.edge d))
      (fun x => visitOf L p (dartPoint L dir d x)) (L.visitCount p) =
      bundleWord L (fun q => decide (q = p)) dir (Γ.edge d) := funext fun _ =>
    List.filter_eq_self.2 fun _ hx => decide_eq_true
      (visitOf_dartPoint_lt dir d (of_decide_eq_true (List.mem_filter.1 hx).2))
  obtain ⟨G, hG, e⟩ := exists_isCombing_towerShuffle B (pointLabel L lab)
    (bundleWord L (fun q => decide (q = p)) dir (Γ.edge d))
    (fun x => visitOf L p (dartPoint L dir d x)) (fun x => x.2.2.1)
    (fun top x hx => (mem_sideWord.1 (List.mem_filter.1 hx).1).2.2) (exitWord L dir p d)
    (entryWord L dir p d) c (L.visitCount p) hc
  have key : ∀ {l : List (Γ.SidePoint L.mid L.corner)}
      {w w' : Bool → List (Γ.SidePoint L.mid L.corner)} (h : w = w')
      (G : pointsObj T (pointLabel L lab) l ⟶
        pointsObj T (pointLabel L lab) (w false ++ w true)),
      IsCombing (fun x => pointObj T (pointLabel L lab x)) (fun x => x.2.2.1) l _ G →
      ∃ G' : pointsObj T (pointLabel L lab) l ⟶
          pointsObj T (pointLabel L lab) (w' false ++ w' true),
        IsCombing (fun x => pointObj T (pointLabel L lab x)) (fun x => x.2.2.1) l _ G' ∧
          (G ≫ (appendIso _ (w false) (w true)).hom) ≫
              eqToHom (congrArg (wordBundle T (pointLabel L lab)) h) =
            G' ≫ (appendIso _ (w' false) (w' true)).hom := by
    rintro l w _ rfl G hG
    exact ⟨G, hG, Category.comp_id _⟩
  obtain ⟨G', hG', e'⟩ := key hall G hG
  refine ⟨G', hG', Eq.trans ?_ e'⟩
  refine Eq.trans ?_ (congrArg (· ≫ eqToHom _) e)
  exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm

/-- A unitary isomorphism at the ends of two morphisms cancels. -/
theorem comp_adjointHom_comp_iso {X X' Y Z : T.Obj} (f : X ⟶ Y) (f' : X' ⟶ Y) (φ : Y ≅ Z)
    (hφ : adjointHom φ.hom = φ.inv) :
    (f ≫ φ.hom) ≫ 𝟙 Z ≫ adjointHom (f' ≫ φ.hom) = (f ≫ 𝟙 Y) ≫ adjointHom f' := by
  simp [adjointHom_comp, hφ]

/-- Gauges that are combings compare as their combings do. -/
theorem gauge_comp_adjointHom_eq {α : Type*} {pt : α → M × Bool} {l l' : List α} {E' : Type*}
    {e e' : E'} (he : e = e') (w : E' → Bool → List α)
    (f : pointsObj T pt l ⟶ pointsObj T pt (w e false ++ w e true))
    (f' : pointsObj T pt l' ⟶ pointsObj T pt (w e' false ++ w e' true)) :
    (f ≫ (appendIso _ (w e false) (w e true)).hom) ≫
        eqToHom (congrArg (fun e => wordBundle T pt (w e)) he) ≫
        adjointHom (f' ≫ (appendIso _ (w e' false) (w e' true)).hom) =
      (f ≫ eqToHom (congrArg (fun e => pointsObj T pt (w e false ++ w e true)) he)) ≫
        adjointHom f' := by
  subst he
  have happ : adjointHom (appendIso (fun a => pointObj T (pt a)) (w e false) (w e true)).hom =
      (appendIso _ (w e false) (w e true)).inv := by
    rw [← adjointHom_appendIso_inv (fun a => pointObj T (pt a)), adjointHom_adjointHom]
  exact comp_adjointHom_comp_iso f f' _ happ

variable {b : {dir : E → D // Γ.IsBranching dir}}
  {c : ∀ (d : D) (i : ℕ), pointsObj T (pointLabel L lab)
      (exitWord L b.1 p d i ++ entryWord L b.1 p d i) ⟶
    pointsObj T (pointLabel L lab) (visitWords L p b.1 d i false ++ visitWords L p b.1 d i true)}
  (hc : letI := B.braidedCategory; ∀ d, ∀ i < L.visitCount p,
    IsCombing (fun x => pointObj T (pointLabel L lab x)) (fun x => x.2.2.1)
      (exitWord L b.1 p d i ++ entryWord L b.1 p d i) _ (c d i))
include hc

open Classical in
/-- **Off the first edge** the gauges of the two darts of an edge cancel. -/
theorem timeGauge_comp_adjointHom_of_ne {d d' : D} (he : Γ.edge d = Γ.edge d')
    (hne : Γ.edge d ≠ Γ.edge (L.start p).1) :
    ∃ h : timeWord L b.1 p d = timeWord L b.1 p d',
      timeGauge T L lab B p b.1 d (c d) ≫
          eqToHom (congrArg (netBundle L (fun q => decide (q = p)) b.1 T lab) he) ≫
          adjointHom (timeGauge T L lab B p b.1 d' (c d')) =
        eqToHom (congrArg (pointsObj T (pointLabel L lab)) h) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  have hne' : Γ.edge d' ≠ Γ.edge (L.start p).1 := he ▸ hne
  have hw : timeWord L b.1 p d = timeWord L b.1 p d' := by
    rw [timeWord_eq_crossWord L b.2, timeWord_eq_crossWord L b.2, ← he,
      if_neg (show ¬Γ.flip (L.start p).1 = d from fun h => hne (by rw [← h, Γ.edge_flip_apply])),
      if_neg (show ¬Γ.flip (L.start p).1 = d' from fun h => hne' (by rw [← h, Γ.edge_flip_apply])),
      if_neg (show ¬(L.start p).1 = d from fun h => hne (by rw [h])),
      if_neg (show ¬(L.start p).1 = d' from fun h => hne' (by rw [h]))]
  refine ⟨hw, ?_⟩
  obtain ⟨G, hG, e⟩ := exists_isCombing_timeGauge B b.1 d (c d) (hc d)
  obtain ⟨G', hG', e'⟩ := exists_isCombing_timeGauge B b.1 d' (c d') (hc d')
  rw [e, e']
  refine (gauge_comp_adjointHom_eq he (bundleWord L (fun q => decide (q = p)) b.1) G G').trans ?_
  clear e e'
  revert G hG G' hG'
  generalize Γ.edge d = e₁, Γ.edge d' = e₂ at he
  subst he
  intro G hG G' hG'
  rw [eqToHom_refl, Category.comp_id]
  exact combing_comp_adjointHom_of_eq B (nodup_bundleWord_append L _ b.1 e₁) hw hG hG'

open Classical in
/-- **On the first edge** the gauge at the dart of the last exit followed by the adjoint of that
at the start is the cut passing the other points as it is higher or lower. -/
theorem timeGauge_comp_adjointHom_of_start :
    letI := B.braidedCategory
    ∃ (h : timeWord L b.1 p (Γ.flip (L.start p).1) = edgePoint L b.1 (L.start p) ::
        crossWord L b.1 p (Γ.edge (L.start p).1) (L.visitCount p))
      (h' : crossWord L b.1 p (Γ.edge (L.start p).1) (L.visitCount p) ++
        [edgePoint L b.1 (L.start p)] = timeWord L b.1 p (L.start p).1),
      timeGauge T L lab B p b.1 (Γ.flip (L.start p).1) (c _) ≫
          eqToHom (congrArg (netBundle L (fun q => decide (q = p)) b.1 T lab)
            (Γ.edge_flip_apply _)) ≫
          adjointHom (timeGauge T L lab B p b.1 (L.start p).1 (c _)) =
        eqToHom (congrArg (pointsObj T (pointLabel L lab)) h) ≫
          passFront (fun x => pointObj T (pointLabel L lab x))
            (L.isHigher b (edgePoint L b.1 (L.start p))) _ _ ≫
          eqToHom (congrArg (pointsObj T (pointLabel L lab)) h') := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  have h : timeWord L b.1 p (Γ.flip (L.start p).1) = edgePoint L b.1 (L.start p) ::
      crossWord L b.1 p (Γ.edge (L.start p).1) (L.visitCount p) := by
    rw [timeWord_eq_crossWord L b.2, if_pos rfl, if_neg (Γ.flip_ne _).symm, Γ.edge_flip_apply,
      List.append_nil, List.singleton_append]
  have h' : crossWord L b.1 p (Γ.edge (L.start p).1) (L.visitCount p) ++
      [edgePoint L b.1 (L.start p)] = timeWord L b.1 p (L.start p).1 := by
    rw [timeWord_eq_crossWord L b.2 p (L.start p).1, if_pos rfl, if_neg (Γ.flip_ne _),
      List.nil_append]
  refine ⟨h, h', ?_⟩
  obtain ⟨G, hG, e⟩ := exists_isCombing_timeGauge B b.1 (Γ.flip (L.start p).1) (c _) (hc _)
  obtain ⟨G', hG', e'⟩ := exists_isCombing_timeGauge B b.1 (L.start p).1 (c _) (hc _)
  rw [e, e']
  refine (gauge_comp_adjointHom_eq (Γ.edge_flip_apply _)
    (bundleWord L (fun q => decide (q = p)) b.1) G G').trans ?_
  clear e e'
  have key : ∀ {t t' : List (Γ.SidePoint L.mid L.corner)} {x : Γ.SidePoint L.mid L.corner}
      {l : List (Γ.SidePoint L.mid L.corner)} (h : t = x :: l) (h' : l ++ [x] = t') {e₁ e₂ : E}
      (he : e₁ = e₂)
      (f : pointsObj T (pointLabel L lab) t ⟶ pointsObj T (pointLabel L lab)
        (bundleWord L (fun q => decide (q = p)) b.1 e₁ false ++
          bundleWord L (fun q => decide (q = p)) b.1 e₁ true))
      (f' : pointsObj T (pointLabel L lab) t' ⟶ pointsObj T (pointLabel L lab)
        (bundleWord L (fun q => decide (q = p)) b.1 e₂ false ++
          bundleWord L (fun q => decide (q = p)) b.1 e₂ true)),
      IsCombing (fun x => pointObj T (pointLabel L lab x)) (fun x => x.2.2.1) t _ f →
      IsCombing (fun x => pointObj T (pointLabel L lab x)) (fun x => x.2.2.1) t' _ f' →
      (f ≫ eqToHom (congrArg (fun e => pointsObj T (pointLabel L lab)
          (bundleWord L (fun q => decide (q = p)) b.1 e false ++
            bundleWord L (fun q => decide (q = p)) b.1 e true)) he)) ≫ adjointHom f' =
        eqToHom (congrArg (pointsObj T (pointLabel L lab)) h) ≫
          passFront (fun x => pointObj T (pointLabel L lab x)) (L.isHigher b x) x l ≫
            eqToHom (congrArg (pointsObj T (pointLabel L lab)) h') := by
    rintro _ _ x l rfl rfl e _ rfl f f' hf hf'
    rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp]
    exact (combing_cut_bundle B L b _ (pointLabel L lab) e hf hf').trans (Category.comp_id _).symm
  exact key h h' (Γ.edge_flip_apply _) G G' hG hG'

end

end Modular

end LatticeConjectures
