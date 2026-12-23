/-
Towers compared with the diagrams that their words are read as.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.CarriedStates
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.TowerDots
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.WordComparison

/-!
# Towers and labelled states

If the word of a tower without ends reads as a diagram, the complex of the tower is compared with
the labelled states of this diagram, crossing by crossing and point by point.  Towers with the same
word, whatever their quantum shifts, are compared at the same time, and the map of a dot from one of
them to another is a dot of the diagram.

## Main definitions

* `FoamCat.WordReading.IsUnder`: spots of a complex and of a word that a comparison identifies.
* `FoamCat.WordTower`: the towers with one word.

## Main results

* `FoamCat.IsStateComparison.comp_iso`: comparisons of isomorphic complexes.
* `FoamCat.WordReading.exists_towerComparisons`: the comparisons.
-/

open CategoryTheory BarNatan
open Canon (LinkDiagram)
open Canon.LinkHomology

noncomputable section

namespace FoamCat

section Transfer

variable {k : Type} [CommRing k] {K L : TangleKom k 0} {D : LinkDiagram} {d : ℤ}
  {φ : ∀ i, EmptyChains L i →ₗ[k] Chains k D}

/-- **An isomorphic complex** has a comparison with the same diagram. -/
theorem IsStateComparison.comp_iso (h : IsStateComparison L D d φ) (e : K.1 ≅ L.1) :
    IsStateComparison K D d fun i => φ i ∘ₗ emptyMap (e.hom.f i) := by
  have hl : ∀ i v, emptyMap (e.inv.f i) (emptyMap (e.hom.f i) v) = v := fun i v => by
    rw [← emptyMap_comp, ← HomologicalComplex.comp_f, e.hom_inv_id, HomologicalComplex.id_f,
      emptyMap_id]
  have hr : ∀ i v, emptyMap (e.hom.f i) (emptyMap (e.inv.f i) v) = v := fun i v => by
    rw [← emptyMap_comp, ← HomologicalComplex.comp_f, e.inv_hom_id, HomologicalComplex.id_f,
      emptyMap_id]
  refine ⟨fun i => (h.injective i).comp (Function.LeftInverse.injective (hl i)), fun i => ?_,
    fun i v => ?_, fun i j v hv g hg => h.quantumDegree i j _ (hv.emptyMap _) g hg⟩
  · rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 fun v => ⟨_, hr i v⟩),
      h.range_eq]
  · rw [LinearMap.comp_apply, h.comm, ← emptyMap_comp, e.hom.comm, emptyMap_comp]
    rfl

/-- A chain map before a comparison takes crossings to crossings. -/
theorem IsCrossingAt.comp {s : SpotState K} {t : SpotState L} {c : Fin D.numCrossings}
    (h : IsCrossingAt φ t c) {f : K.1 ⟶ L.1} (hf : KeepsState f s t) :
    IsCrossingAt (fun i => φ i ∘ₗ emptyMap (f.f i)) s c := by
  classical
  intro i x v g hg
  obtain ⟨y, hy⟩ := exists_apply_single_ne_zero hg
  rw [h i y _ g hy, hf i x y fun e => hy ?_]
  have h0 : emptyMap (f.f i) (Pi.single x v) y = 0 :=
    Finset.sum_eq_zero fun z _ => by
      by_cases hz : z = x
      · subst hz
        rw [show cobEntry (f.f i) z y = 0 from congrArg InducedWideCategory.Hom.hom e,
          Limits.comp_zero]
      · rw [Pi.single_eq_of_ne hz, Limits.zero_comp]
  rw [h0, Pi.single_zero, map_zero]
  rfl

/-- A chain map before a comparison takes points to points. -/
theorem IsPointUnder.comp {A : SpotDot K} {B : SpotDot L}
    {q : MarkedPoint D.toUnorientedDiagram} (h : IsPointUnder φ B q) {f : K.1 ⟶ L.1}
    (hf : CarriesDot f A B) : IsPointUnder (fun i => φ i ∘ₗ emptyMap (f.f i)) A q := fun i v => by
  refine (congrArg (φ i) (funext fun y => ?_)).trans (h i (emptyMap (f.f i) v))
  simp only [emptyMap, spotMap, LinearMap.coe_mk, AddHom.coe_mk, Preadditive.sum_comp,
    Category.assoc]
  exact Finset.sum_congr rfl fun x _ => congrArg (v x ≫ ·) (hf i x y)

/-- Under the comparison `φ` and the reading `R` of the word `w` the spot of the complex is that
of the word. -/
def WordReading.IsUnder {w : List PlanarPiece} (R : WordReading w D)
    (φ : ∀ i, EmptyChains K i →ₗ[k] Chains k D) : Spot K → WordSpot → Prop
  | .inl s, .inl l => ∀ c, R.piece c = l → IsCrossingAt φ s c
  | .inr A, .inr x => IsPlace 0 w x → ∀ q, R.LiesOn x q → IsPointUnder φ A q
  | _, _ => False

theorem WordReading.IsUnder.comp {w : List PlanarPiece} {R : WordReading w D} {f : K.1 ⟶ L.1} :
    ∀ {s : Spot K} {t : Spot L} {x : WordSpot}, R.IsUnder φ t x → Keeps f s t →
      R.IsUnder (fun i => φ i ∘ₗ emptyMap (f.f i)) s x
  | .inl _, .inl _, .inl _, h, hf => fun c hc => (h c hc).comp hf
  | .inr _, .inr _, .inr _, h, hf => fun hx q hq => (h hx q hq).comp hf

end Transfer

section Shift

variable {k : Type} [CommRing k] {Z : TangleKom k 0} {D : LinkDiagram} {H d : ℤ}
  {φ : ∀ i, EmptyChains (Z.shift H 0) i →ₗ[k] Chains k D}

/-- The chains of a complex are those of the complex with a quantum shift. -/
def reshift (φ : ∀ i, EmptyChains (Z.shift H 0) i →ₗ[k] Chains k D) (q : ℤ) :
    ∀ i, EmptyChains (Z.shift H q) i →ₗ[k] Chains k D :=
  φ

theorem IsStateComparison.reshift (h : IsStateComparison (Z.shift H 0) D d φ) (q : ℤ) :
    IsStateComparison (Z.shift H q) D (d - q) (FoamCat.reshift φ q) where
  injective := h.injective
  range_eq := h.range_eq
  comm := h.comm
  quantumDegree i j v hv g hg := by
    refine (h.quantumDegree i (j - q) v (fun x => ?_) g hg).trans (by ring)
    have e : j - q - (((Z.1.X (i - H)).X x).shift + 0) = j - (((Z.1.X (i - H)).X x).shift + q) := by
      ring
    exact e ▸ hv x

theorem WordReading.IsUnder.reshift {w : List PlanarPiece} {R : WordReading w D} (q : ℤ) :
    ∀ {s : Spot Z} {x : WordSpot}, R.IsUnder φ (s.shift H 0) x →
      R.IsUnder (FoamCat.reshift φ q) (s.shift H q) x
  | .inl _, .inl _, h => h
  | .inr _, .inr _, h => h

/-- Added dots act on the chains. -/
theorem AddsSpots.emptyMap_eq {X X' : TangleKom k 0} {q r : ℤ} {A : SpotDot Z}
    {e : X.1 ⟶ (Z.shift H q).1} {e' : X'.1 ⟶ (Z.shift H r).1} {F : X.1 ⟶ X'.1}
    (h : AddsSpots A e (F ≫ e')) {y : MarkedPoint D.toUnorientedDiagram}
    (hy : IsPointUnder φ (A.shift H 0) y) (i : ℤ)
    (v : EmptyChains X i) : reshift φ r i (emptyMap (e'.f i) (emptyMap (F.f i) v)) =
      pointDot k D y (reshift φ q i (emptyMap (e.f i) v)) := by
  refine Eq.trans (congrArg (φ i) ?_) (hy i (emptyMap (e.f i) v))
  refine (emptyMap_comp _ _ _).symm.trans ?_
  exact funext fun y => (Finset.sum_congr rfl fun x _ => (congrArg (v x ≫ ·) (h i x y)).trans
    (Category.assoc _ _ _).symm).trans (Preadditive.sum_comp _ _ _).symm

end Shift

/-- The towers with the word `w` and the homological shift `H`. -/
abbrev WordTower (w : List PlanarPiece) (H : ℤ) : Type :=
  {S : List TowerStage // S ≠ [] ∧ stagesWord S = w ∧ stagesHShift S = H}

/-- **All towers with one word** are compared with the diagram that it reads as, and under these
comparisons the map of a dot from one of the towers to another is the dot of the diagram. -/
theorem WordReading.exists_towerComparisons {k : Type} [Field k] [CharZero k]
    {w : List PlanarPiece} {D : LinkDiagram} (R : WordReading w D) (hD : D.IsPlanar)
    (hw : Fits 0 w) (h0 : wordAfter 0 w = 0) :
    ∃ φ : ∀ (S : WordTower w (-D.numNegative)) (h : towerAfter 0 S.1 = 0) (i : ℤ),
        EmptyChains (castTop h (towerComplex k 0 S.1)) i →ₗ[k] Chains k D,
      (∀ S h, IsStateComparison (castTop h (towerComplex k 0 S.1)) D
          (D.numPositive - 2 * D.numNegative - stagesQShift S.1) (φ S h) ∧
        ∀ p : StagePlace S.1, R.IsUnder (φ S h) ((towerSpot k 0 S.1 p.1.1 p.1.2).castTop h)
          (p.1.2.up (stageOffset S.1 p.1.1))) ∧
      ∀ {S S' h h' x pos f}, IsDotMap x pos S.1 S'.1 h h' f →
        ∃ F, f = (tangleClass k 0).map F ∧ ∀ y, R.LiesOn (stageOffset S.1 pos, x) y → ∀ i v,
          φ S' h' i (emptyMap (F.f i) v) = pointDot k D y (φ S h i v) := by
  obtain ⟨φ, hφ, hc, hp⟩ := R.exists_stateComparison (k := k) hD hw h0 0
  let Z : TangleKom k 0 := castTop h0 (wordComplex k 0 w)
  let ψ : ∀ i, EmptyChains (Z.shift (-D.numNegative) 0) i →ₗ[k] Chains k D := fun i =>
    φ i ∘ₗ emptyMap ((castShiftIso h0 (wordComplex k 0 w) (-D.numNegative) 0).hom.f i)
  have hψ : IsStateComparison (Z.shift (-D.numNegative) 0) D _ ψ := hφ.comp_iso _
  have hu : ∀ x : WordSpot, R.IsUnder ψ (((wordSpot k 0 w x).castTop h0).shift _ _) x := by
    intro x
    refine WordReading.IsUnder.comp ?_ (keeps_castShiftIso h0 _ _ (wordSpot k 0 w x))
    rcases x with l | x
    · rintro c rfl
      exact hc c
    · exact fun hx q hq => hp x q hx hq
  let e (S : WordTower w (-D.numNegative)) (h : towerAfter 0 S.1 = 0) :=
    towerWordIso (k := k) S.2.1 h S.2.2.1 h0 S.2.2.2 rfl
  refine ⟨fun S h i => reshift ψ (stagesQShift S.1) i ∘ₗ emptyMap ((e S h).hom.f i),
    fun S h => ⟨?_, fun p => ?_⟩, ?_⟩
  · have h₁ := (hψ.reshift (stagesQShift S.1)).comp_iso (e S h)
    rwa [sub_zero] at h₁
  · obtain ⟨⟨j, x⟩, s, hs, hx⟩ := p
    exact ((hu _).reshift (stagesQShift S.1)).comp
      (keeps_towerWordIso S.2.1 h S.2.2.1 h0 S.2.2.2 rfl hs hx)
  · rintro S S' h h' x pos f hf
    obtain ⟨F, rfl, hx, hF⟩ := hf.exists_addsSpots
    exact ⟨F, rfl, fun y hy => (hF S.2.1 S'.2.1 S.2.2.1 S'.2.2.1 h0 S.2.2.2 S'.2.2.2).emptyMap_eq
      (hu (.inr (stageOffset S.1 pos, x)) ((congrArg (IsPlace 0 · _) S.2.2.1).mp hx) y hy)⟩

end FoamCat

end
