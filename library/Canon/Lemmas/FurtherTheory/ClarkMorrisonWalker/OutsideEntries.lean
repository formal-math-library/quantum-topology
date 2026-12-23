/-
Entries of chain maps that change a diagram in one hole only, and the saddles outside it.
-/
import Canon.ClarkMorrisonWalker.MoveOneTwo
import Canon.Lemmas.ClarkMorrisonWalker.EntryHomotopy
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.ActSeams

/-!
# Chain maps inside a hole and the saddles outside it

The disoriented complex of a diagram has one saddle for each crossing.  A chain map between the
complexes of two diagrams that differ in the hole `0` of an arc diagram, and whose entries vanish
between states that do not agree outside the hole, commutes with the saddle at each crossing
outside.  There is no sign, as the crossings of the hole come first.

## Main results

* `FurtherTheory.OutsideEntries.laterDisoriented_outside`: the sign of a saddle outside the hole
  depends on the state outside the hole alone;
* `FurtherTheory.OutsideEntries.chainEntry_comp_saddle`: the entries commute with these saddles.
-/

noncomputable section

namespace FurtherTheory.OutsideEntries

open BarNatan CategoryTheory _root_.ClarkMorrisonWalker Diagram Diagram.PD Function Sum

section Edges

variable {R : Type} [CommRing R] {ω : Rˣ} {X Y : OrientedTangleDiagram []}

/-- An edge raises the height by one. -/
theorem edgeMap_eq_zero_of_height {P : PD} {o : P.Orientation} {s t : P.State}
    (h : P.stateHeight o t ≠ P.stateHeight o s + 1) : P.edgeMap o R ω s t = 0 :=
  edgeMap_eq_zero fun ⟨c, hc, e⟩ => h (e ▸ P.stateHeight_update o s c hc)

/-- The entries of a chain map commute with the edges of the two cubes. -/
theorem sum_chainEntry_comp_edgeMap (φ : recordComplex R ω X ⟶ recordComplex R ω Y)
    (a : X.toCode.1.State) (b : Y.toCode.1.State) :
    ∑ t, chainEntry φ a t ≫ Y.toCode.1.edgeMap Y.toCode.2 R ω t b =
      ∑ t, X.toCode.1.edgeMap X.toCode.2 R ω a t ≫ chainEntry φ t b := by
  by_cases hb : Y.toCode.1.stateHeight Y.toCode.2 b = X.toCode.1.stateHeight X.toCode.2 a + 1
  · let r := X.toCode.1.stateHeight X.toCode.2 a
    have h := congrFun (congrFun (φ.comm r (r + 1)) ⟨a, rfl⟩) ⟨b, hb⟩
    refine ((sum_layer (P := fun t => Y.toCode.1.stateHeight Y.toCode.2 t = r) _
      fun t ht => ?_).symm.trans (Eq.trans ?_ (h.trans ?_))).trans
      (sum_layer (P := fun t => X.toCode.1.stateHeight X.toCode.2 t = r + 1) _ fun t ht => ?_)
    · exact (congrArg (· ≫ _) (chainEntry_eq_zero φ ht)).trans Limits.zero_comp
    · refine Eq.trans ?_ ((Mat_.comp_apply _ _ _ _).symm.trans (congrFun (congrFun
        (congrArg (φ.f r ≫ ·) (CochainComplex.of_d (Y.toCode.1.cubeObj Y.toCode.2 _ _)
          (Y.toCode.1.cubeDifferential Y.toCode.2 R ω) r).symm) _) _))
      exact Finset.sum_congr rfl fun t _ => congrArg (· ≫ _) (dif_pos t.2)
    · refine (congrFun (congrFun (congrArg (· ≫ φ.f (r + 1)) (CochainComplex.of_d
        (X.toCode.1.cubeObj X.toCode.2 _ _) (X.toCode.1.cubeDifferential X.toCode.2 R ω) r)) _)
          _).trans ((Mat_.comp_apply _ _ _ _).trans (Finset.sum_congr rfl fun t _ =>
            congrArg (_ ≫ ·) ?_))
      exact (chainEntry_eq_f φ t ⟨b, hb⟩).symm
    · exact (congrArg (· ≫ _) (edgeMap_eq_zero_of_height ht)).trans Limits.zero_comp
  · rw [Finset.sum_eq_zero fun t _ => ?_, Finset.sum_eq_zero fun t _ => ?_]
    · by_cases ht : X.toCode.1.stateHeight X.toCode.2 t =
          X.toCode.1.stateHeight X.toCode.2 a + 1
      · exact (congrArg (_ ≫ ·) (chainEntry_eq_zero φ fun e => hb (e.trans ht))).trans
          Limits.comp_zero
      · exact (congrArg (· ≫ _) (edgeMap_eq_zero_of_height ht)).trans Limits.zero_comp
    · by_cases ht : Y.toCode.1.stateHeight Y.toCode.2 t = X.toCode.1.stateHeight X.toCode.2 a
      · exact (congrArg (_ ≫ ·) (edgeMap_eq_zero_of_height fun e =>
          hb (e.trans (congrArg (· + 1) ht)))).trans Limits.comp_zero
      · exact (congrArg (· ≫ _) (chainEntry_eq_zero φ ht)).trans Limits.zero_comp

/-- A sign can be cancelled. -/
theorem neg_one_pow_smul_cancel {M : Type*} [AddCommGroup M] [Module R M] (k : ℕ) {x y : M}
    (h : (-1 : R) ^ k • x = (-1 : R) ^ k • y) : x = y := by
  have := congrArg ((-1 : R) ^ k • ·) h
  simpa only [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul] using this

/-- A chain map commutes with the saddles at two crossings if all other states on the way have no
entries. -/
theorem chainEntry_comp_saddle_of (φ : recordComplex R ω X ⟶ recordComplex R ω Y)
    {c : X.toCode.1.Crossing} {c' : Y.toCode.1.Crossing} {s : X.toCode.1.State}
    {t : Y.toCode.1.State} (hs : s c = false) (ht : t c' = false)
    (hsign : X.toCode.1.laterDisoriented X.toCode.2 s c =
      Y.toCode.1.laterDisoriented Y.toCode.2 t c')
    (hs₁ : ∀ s₁, s₁ ≠ update s c true → (∃ e, s e = false ∧ s₁ = update s e true) →
      chainEntry φ s₁ (update t c' true) = 0)
    (ht₁ : ∀ t₁, t₁ ≠ t → (∃ e, t₁ e = false ∧ update t c' true = update t₁ e true) →
      chainEntry φ s t₁ = 0) :
    chainEntry φ s t ≫
        DisCob.ofSurface (Y.toCode.1.saddleSurface Y.toCode.2 t (update t c' true)) =
      DisCob.ofSurface (X.toCode.1.saddleSurface X.toCode.2 s (update s c true)) ≫
        chainEntry φ (update s c true) (update t c' true) := by
  have hl := Finset.sum_eq_single (M := stateObject R ω X s ⟶ stateObject R ω Y (update t c' true))
    (f := fun t₁ => chainEntry φ s t₁ ≫
      Y.toCode.1.edgeMap Y.toCode.2 R ω t₁ (update t c' true)) (s := Finset.univ) t
    (fun t₁ _ hne => ?_) fun h => absurd (Finset.mem_univ _) h
  have hr := Finset.sum_eq_single (M := stateObject R ω X s ⟶ stateObject R ω Y (update t c' true))
    (f := fun s₁ => X.toCode.1.edgeMap X.toCode.2 R ω s s₁ ≫
      chainEntry φ s₁ (update t c' true)) (s := Finset.univ) (update s c true)
    (fun s₁ _ hne => ?_) fun h => absurd (Finset.mem_univ _) h
  · refine neg_one_pow_smul_cancel (R := R) (Y.toCode.1.laterDisoriented Y.toCode.2 t c') ?_
    refine (Linear.comp_smul _ _ _ _ _ _).symm.trans ((congrArg (_ ≫ ·)
      (edgeMap_edge ht rfl).symm).trans ((hl.symm.trans
        (sum_chainEntry_comp_edgeMap φ s (update t c' true))).trans (hr.trans
          ((congrArg (· ≫ _) (edgeMap_edge hs rfl)).trans ?_))))
    exact (congrArg (fun k : ℕ => ((-1 : R) ^ k • DisCob.ofSurface (X.toCode.1.saddleSurface
      X.toCode.2 s (update s c true))) ≫ chainEntry φ (update s c true) (update t c' true))
        hsign).trans (Linear.smul_comp _ _ _ _ _ _)
  · by_cases h : ∃ e, s e = false ∧ s₁ = update s e true
    · exact (congrArg (_ ≫ ·) (hs₁ s₁ hne h)).trans Limits.comp_zero
    · exact (congrArg (· ≫ _) (edgeMap_eq_zero h)).trans Limits.zero_comp
  · by_cases h : ∃ e, t₁ e = false ∧ update t c' true = update t₁ e true
    · exact (congrArg (· ≫ _) (ht₁ t₁ hne h)).trans Limits.zero_comp
    · exact (congrArg (_ ≫ ·) (edgeMap_eq_zero h)).trans Limits.comp_zero

end Edges

variable {d : ℕ} {s₀ : List Bool} {ss : Fin d → List Bool}
  {D : OrientedPlanarArcCode (Fin (d + 1)) (withActiveString s₀ ss) []}
  {L L' : OrientedTangleDiagram s₀} {T : ∀ j, OrientedTangleDiagram (ss j)}
  {m : ℕ} {J : D.PieceRegion (withActive L T) → Fin m}
  {ν : Fin (Fintype.card (D.SeamLoop (withActive L T))) ≃ D.SeamLoop (withActive L T)}
  {hJ : D.IsRegionGluing (withActive L T) J}

/-- The oriented resolution of a crossing of a diagram. -/
def orientedAt {s : List Bool} (K : OrientedTangleDiagram s) (c : Fin K.numCrossings) : Bool :=
  (K.start (inr ⟨c, 0⟩) == K.start (inr ⟨c, 1⟩)) == K.oddOver c

/-- The crossings of the hole come first. -/
theorem val_holeCrossing (c : Fin L.numCrossings) : ((holeCrossing L T).symm (inl c) : ℕ) = c := by
  refine (finSigmaFinEquiv_apply (n := fun j => (withActive L T j).numCrossings) ⟨0, c⟩).trans ?_
  exact (congrArg (· + (c : ℕ)) Finset.sum_empty).trans (zero_add _)

/-- Outside the hole the crossings of the composite follow those of the hole. -/
theorem val_outsideCrossing (y : Σ j, Fin (T j).numCrossings) :
    ((holeCrossing L T).symm (inr y) : ℕ) =
      L.numCrossings + (finSigmaFinEquiv (m := d) (n := fun j => (T j).numCrossings) y : ℕ) := by
  refine (finSigmaFinEquiv_apply (n := fun j => (withActive L T j).numCrossings)
    ⟨y.1.succ, y.2⟩).trans ?_
  rw [finSigmaFinEquiv_apply, ← add_assoc]
  exact congrArg (· + (y.2 : ℕ)) (Fin.sum_univ_succ _)

/-- The composite keeps the over strands outside the hole. -/
theorem oddOver_outsideCrossing (y : Σ j, Fin (T j).numCrossings) :
    (D.composite (withActive L T) J ν hJ).oddOver ((holeCrossing L T).symm (inr y)) =
      (T y.1).oddOver y.2 :=
  congrArg (fun z : Σ i, Fin (withActive L T i).numCrossings =>
    (withActive L T z.1).oddOver z.2) (finSigmaFinEquiv.symm_apply_apply
      (⟨y.1.succ, y.2⟩ : Σ i, Fin (withActive L T i).numCrossings))

/-- The oriented resolution of a crossing outside the hole. -/
theorem orientedState_outsideCrossing (y : Σ j, Fin (T j).numCrossings) :
    (D.composite (withActive L T) J ν hJ).toCode.1.orientedState
        (D.composite (withActive L T) J ν hJ).toCode.2 ((holeCrossing L T).symm (inr y)) =
      orientedAt (T y.1) y.2 :=
  (orientedState_apply _ _ _).trans (congrArg₂ (· == ·)
    (congrArg₂ (· == ·) (out_outsideCrossing y 0) (out_outsideCrossing y 1))
    ((by simp [OrientedTangleDiagram.toCode, OrientedTangleDiagram.toPD, PD.oddOver,
      PD.overOfOdd] : _ = (D.composite (withActive L T) J ν hJ).oddOver _).trans
        (oddOver_outsideCrossing y)))

/-- The later crossings outside the hole are counted in the diagrams there. -/
theorem laterDisoriented_outside (a : Fin (D.composite (withActive L T) J ν hJ).numCrossings → Bool)
    (y : Σ j, Fin (T j).numCrossings) :
    (D.composite (withActive L T) J ν hJ).toCode.1.laterDisoriented
        (D.composite (withActive L T) J ν hJ).toCode.2 a ((holeCrossing L T).symm (inr y)) =
      Nat.card {z : Σ j, Fin (T j).numCrossings //
        (finSigmaFinEquiv (m := d) (n := fun j => (T j).numCrossings) y : ℕ) <
            finSigmaFinEquiv (m := d) (n := fun j => (T j).numCrossings) z ∧
          a ((holeCrossing L T).symm (inr z)) ≠ orientedAt (T z.1) z.2} := by
  have hlater : ∀ (P : PD) (o : P.Orientation) (u : P.State) (x : P.Crossing),
      P.laterDisoriented o u x = Nat.card {y // x < y ∧ P.IsDisorientedAt o u y} :=
    fun P o u x => (Nat.subtype_card _ fun y =>
      Finset.mem_filter.trans (and_iff_right (Finset.mem_univ y))).symm
  have hlt : ∀ z : Σ j, Fin (T j).numCrossings,
      (holeCrossing L T).symm (inr y) < (holeCrossing L T).symm (inr z) ↔
        (finSigmaFinEquiv (m := d) (n := fun j => (T j).numCrossings) y : ℕ) <
          finSigmaFinEquiv (m := d) (n := fun j => (T j).numCrossings) z := fun z => by
    rw [Fin.lt_def, val_outsideCrossing, val_outsideCrossing, Nat.add_lt_add_iff_left]
  have hdis : ∀ z : Σ j, Fin (T j).numCrossings,
      (D.composite (withActive L T) J ν hJ).toCode.1.IsDisorientedAt
          (D.composite (withActive L T) J ν hJ).toCode.2 a ((holeCrossing L T).symm (inr z)) ↔
        a ((holeCrossing L T).symm (inr z)) ≠ orientedAt (T z.1) z.2 := fun z =>
    iff_of_eq (congrArg (a _ ≠ ·) (orientedState_outsideCrossing z))
  refine (hlater _ _ _ _).trans (Nat.card_eq_of_bijective
    (fun z => ⟨(holeCrossing L T).symm (inr z.1), (hlt z.1).2 z.2.1, (hdis z.1).2 z.2.2⟩)
    ⟨fun z z' e => Subtype.ext (inr_injective ((holeCrossing L T).symm.injective
      (congrArg Subtype.val e))), fun x => ?_⟩).symm
  obtain ⟨x, h₁, h₂⟩ := x
  obtain ⟨c | z, rfl⟩ := (holeCrossing L T).symm.surjective x
  · refine absurd (Fin.lt_def.1 h₁) (not_lt.2 ?_)
    rw [val_outsideCrossing]
    exact ((val_holeCrossing c).trans_lt c.2).le.trans (Nat.le_add_right _ _)
  · exact ⟨⟨z, (hlt z).1 h₁, (hdis z).1 h₂⟩, rfl⟩

variable {m' : ℕ} {J' : D.PieceRegion (withActive L' T) → Fin m'}
  {ν' : Fin (Fintype.card (D.SeamLoop (withActive L' T))) ≃ D.SeamLoop (withActive L' T)}
  {hJ' : D.IsRegionGluing (withActive L' T) J'} {R : Type} [CommRing R] {ω : Rˣ}

/-- **A chain map inside the hole commutes with the saddles outside it**, without a sign: so does
every chain map without entries between states that disagree outside the hole. -/
theorem chainEntry_comp_saddle
    {φ : recordComplex R ω (D.composite (withActive L T) J ν hJ) ⟶
      recordComplex R ω (D.composite (withActive L' T) J' ν' hJ')}
    (hφ : ∀ s t, ¬ AgreesOutside L L' T s t → chainEntry φ s t = 0)
    (y : Σ j, Fin (T j).numCrossings) (s t) (hs : s ((holeCrossing L T).symm (inr y)) = false)
    (ht : t ((holeCrossing L' T).symm (inr y)) = false) :
    chainEntry φ s t ≫
        DisCob.ofSurface ((D.composite (withActive L' T) J' ν' hJ').toCode.1.saddleSurface
          (D.composite (withActive L' T) J' ν' hJ').toCode.2 t
          (update t ((holeCrossing L' T).symm (inr y)) true)) =
      DisCob.ofSurface ((D.composite (withActive L T) J ν hJ).toCode.1.saddleSurface
          (D.composite (withActive L T) J ν hJ).toCode.2 s
          (update s ((holeCrossing L T).symm (inr y)) true)) ≫
        chainEntry φ (update s ((holeCrossing L T).symm (inr y)) true)
          (update t ((holeCrossing L' T).symm (inr y)) true) := by
  have ne : ∀ (K : OrientedTangleDiagram s₀) {z : Σ j, Fin (T j).numCrossings}, z ≠ y →
      (holeCrossing K T).symm (inr z) ≠ (holeCrossing K T).symm (inr y) := fun K _ h e =>
    h (inr_injective ((holeCrossing K T).symm.injective e))
  by_cases hst : AgreesOutside L L' T s t
  · refine chainEntry_comp_saddle_of φ hs ht ?_ (fun s₁ hne ⟨e, _, he⟩ => hφ _ _ fun h => ?_)
      fun t₁ hne ⟨e, he₁, he⟩ => hφ _ _ fun h => hne ?_
    · refine (laterDisoriented_outside s y).trans (Eq.trans ?_ (laterDisoriented_outside t y).symm)
      exact Nat.card_congr (Equiv.subtypeEquivRight fun z =>
        and_congr_right' (iff_of_eq (congrArg (· ≠ orientedAt (T z.1) z.2) (hst z))))
    · have h' := (h y).trans (update_self _ _ _)
      rw [he] at h'
      by_cases hc : (holeCrossing L T).symm (inr y) = e
      · exact hne (he.trans (congrArg (update s · true) hc.symm))
      · exact Bool.false_ne_true (hs.symm.trans ((update_of_ne hc _ _).symm.trans h'))
    · have h' := hs.symm.trans (h y)
      have hc : (holeCrossing L' T).symm (inr y) = e := by
        by_contra hc
        have := (update_self ((holeCrossing L' T).symm (inr y)) true t).symm.trans
          ((congrFun he _).trans (update_of_ne hc _ _))
        exact Bool.false_ne_true (h'.trans this.symm)
      funext x
      by_cases hx : x = (holeCrossing L' T).symm (inr y)
      · exact (congrArg t₁ hx).trans (h'.symm.trans (ht.symm.trans (congrArg t hx).symm))
      · exact (update_of_ne (fun e' => hx (e'.trans hc.symm)) _ _).symm.trans
          ((congrFun he x).symm.trans (update_of_ne hx _ _))
  · refine ((congrArg (· ≫ _) (hφ s t hst)).trans Limits.zero_comp).trans
      ((congrArg (_ ≫ ·) (hφ _ _ fun h => hst fun z => ?_)).trans Limits.comp_zero).symm
    by_cases hz : z = y
    · rw [hz, hs, ht]
    · exact (update_of_ne (ne L hz) _ _).symm.trans ((h z).trans (update_of_ne (ne L' hz) _ _))

/-- The maps of a birth, a death or a saddle have no entries between states that disagree outside
the hole. -/
theorem chainEntry_eq_zero_of_isMorseMap
    {φ : recordComplex R ω (D.composite (withActive L T) J ν hJ) ⟶
      recordComplex R ω (D.composite (withActive L' T) J' ν' hJ')} (hφ : IsMorseMap φ) (s t)
    (h : ¬ AgreesOutside L L' T s t) : chainEntry φ s t = 0 :=
  (hφ.2 s t).elim (fun h' => absurd h'.1 h) fun h' => h'.2

end FurtherTheory.OutsideEntries
