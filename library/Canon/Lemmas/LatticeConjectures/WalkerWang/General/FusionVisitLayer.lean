/-
The layer of a visit at a fusion vertex.
-/
import Canon.Lemmas.LatticeConjectures.Modular.FusionVisitLegs
import Canon.Lemmas.LatticeConjectures.Modular.VisitLeave
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.FusionVisitChords
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.VisitGauges

/-!
# The layer of a visit at a fusion vertex

In the bundles of its two points the open vertex of a visit at a fusion vertex is the string that
undoes the walk of the visit, times the conjugate of the scalar of the visit.

## Main results

* `LatticeConjectures.Modular.pointEnter_start`: the start.
* `LatticeConjectures.Modular.visitState_leave`: the end leaves.
* `LatticeConjectures.Modular.visitLayer_fusionVisitFamily`: the layer.
-/

open CategoryTheory MonoidalCategory BraidSlide FusionTheory FusionTheory.SplittingVertex
  CombinatorialMapB

universe u

namespace LatticeConjectures.Modular

section Families

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- The exit of an end is natural in the objects on the legs. -/
theorem pointLeave_naturality (s : M) : ∀ (o : Leg) {A A' X X' : T.Obj} (f : A ⟶ A') (g : X ⟶ X'),
    entryObj T s o .root ◁ insMap (simpleObj T (T.dual s)) f g (gap (o, true)) ≫
        pointLeave s o A' X' =
      pointLeave s o A X ≫ ((entryObj T s o .fst ◁ f) ⊗ₘ (entryObj T s o .snd ◁ g))
  | .root, A, A', X, X', f, g => by
    simp only [pointLeave, insMap, gap, entryObj]
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc]
    monoidal
  | .fst, A, A', X, X', f, g => by
    simp only [pointLeave, insMap, gap, entryObj, tensorHom_def]
    monoidal
  | .snd, A, A', X, X', f, g => by
    simp only [pointLeave, insMap, gap, entryObj, tensorHom_def]
    monoidal

/-- The string of a point in its sheet, the point and the sheet given otherwise. -/
theorem exists_singleWords_congr {α : Type*} {pt : α → M × Bool} {a a' : α} {t t' : Bool}
    (ha : a = a') (ht : t = t') {w : Bool → List α} (e : w = singleWords t a) {X : T.Obj}
    (hX : X = pointObj T (pt a)) (f : X ⟶ wordBundle T pt w)
    (h : f ≫ eqToHom (congrArg (wordBundle T pt) e) =
      eqToHom hX ≫ (singleBundle T pt a t).hom) :
    ∃ e' : w = singleWords t' a', ∀ hX' : X = pointObj T (pt a'),
      f ≫ eqToHom (congrArg (wordBundle T pt) e') =
        eqToHom hX' ≫ (singleBundle T pt a' t').hom := by
  subst ha ht
  exact ⟨e, fun _ => h⟩

/-- The family of a visit followed by changes of the two bundles on each leg. -/
theorem fusionVisitFamily_app_comp (B : T.Braiding) (s : M) {i o : Leg}
    (w : Walk (o, true) (i, true)) {N₁ N₂ W₁ W₂ : T.Obj} (n₁ : exitObj T s i .fst ⟶ N₁)
    (n₂ : exitObj T s i .snd ⟶ N₂) (m₁ : entryObj T s o .fst ⊗ N₁ ⟶ W₁)
    (m₂ : entryObj T s o .snd ⊗ N₂ ⟶ W₂) (A X : T.Obj) :
    (fusionVisitFamily B s w).app A X ≫
        (((entryObj T s o .fst ◁ n₁ ≫ m₁) ▷ A) ⊗ₘ ((entryObj T s o .snd ◁ n₂ ≫ m₂) ▷ X)) =
      (α_ _ _ _).hom ≫ entryObj T s o .root ◁ (pointEnter s i A X ≫
          insMap (simpleObj T (T.dual s)) (n₁ ▷ A) (n₂ ▷ X) (gap (i, true)) ≫
            (walkHom B (simpleObj T (T.dual s)) _ _ w).inv) ≫
        pointLeave s o _ _ ≫
          (((α_ _ _ A).inv ≫ m₁ ▷ A) ⊗ₘ ((α_ _ _ X).inv ≫ m₂ ▷ X)) := by
  rw [fusionVisitFamily_app, walkHom_inv_naturality B]
  simp only [Category.assoc, whiskerLeft_comp, comp_whiskerRight, tensorHom_comp_tensorHom]
  rw [reassoc_of% pointLeave_naturality s o (n₁ ▷ A) (n₂ ▷ X), tensorHom_comp_tensorHom,
    associator_inv_naturality_middle_assoc, associator_inv_naturality_middle_assoc]

/-- An equation up to a scalar that ends in a move, solved for what comes before the move. -/
theorem comp_inv_of_smul_eq {I Y Z U W : T.Obj} (a : I ⟶ Y) (b : Y ⟶ Z) (g : I ⟶ U) (g' : U ⟶ W)
    (e : W ≅ Z) {c d : ℂ} (hc : d * c = 1) (h : c • (a ≫ b) = g ≫ g' ≫ e.hom) :
    a ≫ b ≫ e.inv = d • (g ≫ g') := by
  have h' := congrArg (fun f => d • f ≫ e.inv) h
  simpa [smul_smul, hc] using h'

/-- An equation up to a scalar after a move undone, solved for what comes before it. -/
theorem comp_hom_of_comp_inv_eq {I Y Z U W : T.Obj} (a : I ⟶ Y) (b : Y ⟶ Z) (u : Z ⟶ W)
    (e : U ≅ W) (g : I ⟶ U) {c : ℂ} (h : a ≫ b ≫ u ≫ e.inv = c • g) :
    a ≫ b ≫ u = c • (g ≫ e.hom) := by
  have h' := congrArg (· ≫ e.hom) h
  simpa using h'

/-- Changes of the bundles on both legs join into the last changes. -/
theorem smul_comp_leg_maps {Y Y' Z₁ Z₂ W₁ W₂ U₁ U₂ A X : T.Obj} {c : ℂ}
    (x : Y ⟶ (W₁ ⊗ A) ⊗ (W₂ ⊗ X)) (f : Y ⟶ Y') (f' : Y' ⟶ (Z₁ ⊗ A) ⊗ (Z₂ ⊗ X))
    (g₁ G₁ : Z₁ ⟶ W₁) (g₂ G₂ : Z₂ ⟶ W₂) (h₁ : W₁ ⟶ U₁) (h₂ : W₂ ⟶ U₂)
    (hx : x = c • (f ≫ f' ≫ (g₁ ▷ A ⊗ₘ g₂ ▷ X))) (hG₁ : G₁ = g₁) (hG₂ : G₂ = g₂) :
    x ≫ (h₁ ▷ A ⊗ₘ h₂ ▷ X) = c • ((f ≫ f') ≫ ((G₁ ≫ h₁) ▷ A ⊗ₘ (G₂ ≫ h₂) ▷ X)) := by
  subst hx hG₁ hG₂
  simp only [Linear.smul_comp, Category.assoc, tensorHom_comp_tensorHom, comp_whiskerRight]

/-- The start, the chords and the exit of a visit make its layer. -/
theorem smul_layer_eq {I N E₀ R Y S' Z A X : T.Obj} (n : I ⟶ N) (m : E₀ ⊗ N ⟶ R)
    (fam : R ⊗ (A ⊗ X) ⟶ Z) (ent : I ⊗ (A ⊗ X) ⟶ Y) (cap : N ⊗ (A ⊗ X) ⟶ S') (pl : S' ⟶ Y)
    (lv : E₀ ⊗ Y ⟶ Z) {K c d : ℂ} (f : (E₀ ⊗ I) ⊗ (A ⊗ X) ⟶ Z)
    (hf : f = (α_ _ _ _).hom ≫ E₀ ◁ ent ≫ lv) (hent : ent = K • ((n ▷ (A ⊗ X) ≫ cap) ≫ pl))
    (hleave : (α_ _ _ _).hom ≫ E₀ ◁ (cap ≫ pl) ≫ lv = c • (m ▷ (A ⊗ X) ≫ fam))
    (hd : d * (K * c) = 1) : (E₀ ◁ n ≫ m) ▷ (A ⊗ X) ≫ fam = d • f := by
  subst hf hent
  simp only [MonoidalLinear.whiskerLeft_smul, Linear.smul_comp, Linear.comp_smul,
    whiskerLeft_comp, Category.assoc] at hleave ⊢
  rw [← associator_naturality_middle_assoc, hleave, Linear.comp_smul, smul_smul, smul_smul,
    mul_assoc, hd, one_smul, comp_whiskerRight, Category.assoc]

end Families

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} (L : PlaquetteCurves Γ P) {p : P} {b : {dir : E → D // Γ.IsBranching dir}}
  {M : Type u} [Fintype M] [DecidableEq M] (T : FusionTheory M) (lab : P → M) (hΓ : Γ.IsTrivalent)
  {r : D} (hr : Γ.IsRoot b.1 r)
  (ho : b.1 (Γ.edge r) = r) {i : ℕ}
include hΓ hr ho

/-- The point of an edge at a fusion vertex. -/
theorem edgePoint_of_vert {y : Γ.SidePoint L.mid L.corner} (hy : Γ.vert y.1 = Γ.vert r) :
    edgePoint L b.1 y = if FusionVertex.leg Γ r y.1 = .root then y else joinPoint y := by
  have h := dir_dart_iff (Γ := Γ) hr ho (FusionVertex.leg Γ r y.1)
  rw [FusionVertex.dart_leg hΓ hy] at h
  simp only [edgePoint, h]

variable (hi : i < L.visitCount p) (hv : Γ.vert (L.entryPoint p i).1 = Γ.vert r)
include hv

/-- The bundle of the exit at a leg of a fusion vertex as the exit in its sheet. -/
noncomputable def fusionExitBundle (l : Leg) :
    entryObj T (lab p) (FusionVertex.leg Γ r (L.exitPoint (L.entryPoint p i)).1) l ≅
      wordBundle T (pointLabel L lab) (exitSheets L b.1 p (FusionVertex.dart Γ r l) i) :=
  fusionExitIso L T lab hΓ hr ho hv l ≪≫
    sheetIso T (pointLabel L lab) (fun x => x.2.2.1) (length_exitWord_le L _ i)

variable (B : T.Braiding)

omit hi in
/-- The bundle of the entry at a leg: the entering point in its sheet at the leg of the entry, the
empty bundle at the others. -/
theorem exists_fusionEntryBundle_eq {t : Bool}
    (hside : (edgePoint L b.1 (L.entryPoint p i)).2.2.1 = t) (l : Leg) :
    (FusionVertex.leg Γ r (L.entryPoint p i).1 = l →
      ∃ e : entrySheets L b.1 p (FusionVertex.dart Γ r l) i =
          singleWords t (edgePoint L b.1 (L.entryPoint p i)),
        ∀ hX : exitObj T (lab p) (FusionVertex.leg Γ r (L.entryPoint p i).1) l =
            pointObj T (pointLabel L lab (edgePoint L b.1 (L.entryPoint p i))),
          (fusionEntryBundle L T lab hΓ hr ho hv l).hom ≫ eqToHom (congrArg _ e) =
            eqToHom hX ≫ (singleBundle T (pointLabel L lab)
              (edgePoint L b.1 (L.entryPoint p i)) t).hom) ∧
      (FusionVertex.leg Γ r (L.entryPoint p i).1 ≠ l →
      ∃ e : entrySheets L b.1 p (FusionVertex.dart Γ r l) i = fun _ => [],
        ∀ hX : exitObj T (lab p) (FusionVertex.leg Γ r (L.entryPoint p i).1) l = 𝟙_ T.Obj,
          (fusionEntryBundle L T lab hΓ hr ho hv l).hom ≫ eqToHom (congrArg _ e) =
            eqToHom hX ≫ emptyBundle (pointLabel L lab) rfl) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hX₀ : exitObj T (lab p) (FusionVertex.leg Γ r (L.entryPoint p i).1) l =
        pointObj T (pointLabel L lab (edgePoint L b.1 (L.entryPoint p i))) := by
      subst h
      exact exitObj_leg_entry L T lab hΓ hr ho hv
    obtain ⟨e, he⟩ := eqToHom_comp_sheetIso_single (T := T) (pt := pointLabel L lab)
      (over := fun x : Γ.SidePoint L.mid L.corner => x.2.2.1)
      ((entryWord_dart L hΓ hv l).trans (if_pos h)) (length_entryWord_le L _ i) rfl hX₀
    obtain ⟨e', he'⟩ := exists_singleWords_congr rfl hside e _ _ ((Category.assoc _ _ _).trans he)
    refine ⟨e', fun hX => ?_⟩
    rw [fusionEntryBundle, fusionEntryIso, dif_pos h]
    simpa using he' hX
  · obtain ⟨e, he⟩ := eqToHom_comp_sheetIso_nil (T := T) (pt := pointLabel L lab)
      (over := fun x : Γ.SidePoint L.mid L.corner => x.2.2.1)
      ((entryWord_dart L hΓ hv l).trans (if_neg h)) (length_entryWord_le L _ i)
      ((exitObj_of_ne T (lab p) h).1)
    refine ⟨e, fun hX => ?_⟩
    rw [fusionEntryBundle, fusionEntryIso, dif_neg h, ← he, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
    rfl

omit hi in
/-- The bundle of the exit at a leg: the leaving point in its sheet at the leg of the exit, the
empty bundle at the others. -/
theorem exists_fusionExitBundle_eq {t : Bool}
    (hside : (edgePoint L b.1 (L.exitPoint (L.entryPoint p i))).2.2.1 = t) (l : Leg) :
    (FusionVertex.leg Γ r (L.exitPoint (L.entryPoint p i)).1 = l →
      ∃ e : exitSheets L b.1 p (FusionVertex.dart Γ r l) i =
          singleWords t (edgePoint L b.1 (L.exitPoint (L.entryPoint p i))),
        ∀ hX : entryObj T (lab p) (FusionVertex.leg Γ r (L.exitPoint (L.entryPoint p i)).1) l =
            pointObj T (pointLabel L lab (edgePoint L b.1 (L.exitPoint (L.entryPoint p i)))),
          (fusionExitBundle L T lab hΓ hr ho hv l).hom ≫ eqToHom (congrArg _ e) =
            eqToHom hX ≫ (singleBundle T (pointLabel L lab)
              (edgePoint L b.1 (L.exitPoint (L.entryPoint p i))) t).hom) ∧
      (FusionVertex.leg Γ r (L.exitPoint (L.entryPoint p i)).1 ≠ l →
      ∃ e : exitSheets L b.1 p (FusionVertex.dart Γ r l) i = fun _ => [],
        ∀ hX : entryObj T (lab p) (FusionVertex.leg Γ r (L.exitPoint (L.entryPoint p i)).1) l =
            𝟙_ T.Obj,
          (fusionExitBundle L T lab hΓ hr ho hv l).hom ≫ eqToHom (congrArg _ e) =
            eqToHom hX ≫ emptyBundle (pointLabel L lab) rfl) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hX₀ : entryObj T (lab p) (FusionVertex.leg Γ r (L.exitPoint (L.entryPoint p i)).1) l =
        pointObj T (pointLabel L lab (edgePoint L b.1 (L.exitPoint (L.entryPoint p i)))) := by
      subst h
      exact entryObj_leg_exit L T lab hΓ hr ho hv
    obtain ⟨e, he⟩ := eqToHom_comp_sheetIso_single (T := T) (pt := pointLabel L lab)
      (over := fun x : Γ.SidePoint L.mid L.corner => x.2.2.1)
      ((exitWord_dart L hΓ hv l).trans (if_pos h)) (length_exitWord_le L _ i) rfl hX₀
    obtain ⟨e', he'⟩ := exists_singleWords_congr rfl hside e _ _ ((Category.assoc _ _ _).trans he)
    refine ⟨e', fun hX => ?_⟩
    rw [fusionExitBundle, fusionExitIso, dif_pos h]
    simpa using he' hX
  · obtain ⟨e, he⟩ := eqToHom_comp_sheetIso_nil (T := T) (pt := pointLabel L lab)
      (over := fun x : Γ.SidePoint L.mid L.corner => x.2.2.1)
      ((exitWord_dart L hΓ hv l).trans (if_neg h)) (length_exitWord_le L _ i)
      ((exitObj_of_ne T (lab p) h).2)
    refine ⟨e, fun hX => ?_⟩
    rw [fusionExitBundle, fusionExitIso, dif_neg h, ← he, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
    rfl

omit hΓ hv in
include hi in
/-- The words before a chord are the words of the visit, restricted to the passed points. -/
theorem fusionWord_passed {k : ℕ} (hkv : k < L.visitLength (L.entryPoint p i)) (top : Bool) :
    (VertexWords.mk (entrySheets L b.1 p (FusionVertex.dart Γ r .root) i)
      (entrySheets L b.1 p (FusionVertex.dart Γ r .fst) i)
      (entrySheets L b.1 p (FusionVertex.dart Γ r .snd) i)
      (passedCorners L p b.1 r i k)).word joinPoint top =
      ((fusionWords L p b.1 r i).word joinPoint top).filter (fusionPassed L p i k) := by
  have hb := fun top => entrySheets_eq_filter_fusionPassed b.2 hr ho hi hkv top
  rw [← (fusionWords L p b.1 r i).word_select joinPoint
    (qr := fun x => fusionPassed L p i k (joinPoint x)) (q₁ := fusionPassed L p i k)
    (q₂ := fusionPassed L p i k) (qc := fusionPassed L p i k) (fun _ _ _ => rfl)
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (fun j x hx => ⟨rfl, (fusionPassed_joinPoint hi hkv hx).symm⟩) top]
  refine congrArg (fun W => VertexWords.word W joinPoint top) ?_
  simp only [VertexWords.select, VertexWords.mk.injEq]
  exact ⟨funext fun t => (hb t).1, funext fun t => (hb t).2.1, funext fun t => (hb t).2.2, rfl⟩

omit hΓ hv in
include hi B in
open Classical in
/-- Without the chord that is passed the words before it have cups. -/
theorem exists_isCups_fusionWord_passed {k : ℕ} (hkv : k < L.visitLength (L.entryPoint p i)) :
    ∃ f, IsCups (obj := fun a => pointObj T (pointLabel L lab a)) (vertexChord L true)
      (cupAt (pointLabel_vertexChord lab true))
      (((VertexWords.mk (entrySheets L b.1 p (FusionVertex.dart Γ r .root) i)
        (entrySheets L b.1 p (FusionVertex.dart Γ r .fst) i)
        (entrySheets L b.1 p (FusionVertex.dart Γ r .snd) i)
        (passedCorners L p b.1 r i k)).word joinPoint
          (L.next^[k] (L.entryPoint p i)).2.2.1).filter
          fun v => decide (v ≠
            vertexChord L true (joinPoint (L.chord (L.next^[k] (L.entryPoint p i)))))) f := by
  set y := L.next^[k] (L.entryPoint p i) with hy
  have hbase := hasCups_fusionWords (L := L) (p := p) (M := M) (T := T) (i := i) b.2 hr ho B lab
  have hτz : vertexChord L true (joinPoint (L.chord y)) = joinPoint y := by
    rw [vertexChord_joinPoint, L.chord_chord]
  rw [fusionWord_passed L hr ho hi hkv, List.filter_filter, hτz]
  refine hbase.exists_filter _ B (involutive_vertexChord true) _ fun v _ => ?_
  have hq : fusionPassed L p i k (joinPoint (L.chord y)) = false := by
    rw [fusionPassed, joinPoint_joinPoint, hy, passedPoint_chord_iterate hi hkv hkv]
    simp
  by_cases h₁ : v = joinPoint (L.chord y)
  · simp [h₁, hτz, hq]
  by_cases h₂ : v = joinPoint y
  · simp [h₂, vertexChord_joinPoint, hq]
  have h₃ : vertexChord L true v ≠ joinPoint y := fun h => h₁ <| by
    rw [← involutive_vertexChord (L := L) true v, h, vertexChord_joinPoint]
  have hp : fusionPassed L p i k (vertexChord L true v) = fusionPassed L p i k v := by
    simp only [fusionPassed, vertexChord, cond_true, joinPoint_joinPoint]
    refine passedPoint_chord (fun e => h₁ ?_) (fun e => h₂ ?_)
    · rw [← joinPoint_joinPoint v, e]
    · rw [← joinPoint_joinPoint v, e]
  simp [h₂, h₃, hp]

omit hi in
/-- **The start.** The end brought in from the entering point is the vertex of the entry with the
end, times the twist of a start on the middle of the root. -/
theorem pointEnter_start (A X : T.Obj) :
    letI := B.braidedCategory
    pointEnter (lab p) (FusionVertex.leg Γ r (L.entryPoint p i).1) A X ≫
        insMap (simpleObj T (T.dual (lab p)))
          ((fusionEntryBundle L T lab hΓ hr ho hv .fst).hom ▷ A)
          ((fusionEntryBundle L T lab hΓ hr ho hv .snd).hom ▷ X)
          (gap (FusionVertex.leg Γ r (L.entryPoint p i).1, true)) ≫
        (place (L.entryPoint p i).2.2.1 (simpleObj T (T.dual (lab p)))
          [wordBundle T (pointLabel L lab) (entrySheets L b.1 p (FusionVertex.dart Γ r .fst) i) ⊗ A,
            wordBundle T (pointLabel L lab)
              (entrySheets L b.1 p (FusionVertex.dart Γ r .snd) i) ⊗ X]
          (gap (FusionVertex.leg Γ r (L.entryPoint p i).1, true))).inv =
      (if (L.entryPoint p i).1 = r then turnPhase B (L.entryPoint p i).2.2.1 (lab p) else 1) •
        visitState L T lab hΓ hr ho hv B 0 A X := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  have hroot : (L.entryPoint p i).1 = r ↔
      FusionVertex.leg Γ r (L.entryPoint p i).1 = .root := by
    refine ⟨fun h => by simp [FusionVertex.leg, h], fun h => ?_⟩
    rw [← FusionVertex.dart_leg hΓ hv, h]
    rfl
  have ha := edgePoint_of_vert L hΓ hr ho hv
  have hside : (edgePoint L b.1 (L.entryPoint p i)).2.2.1 = (L.entryPoint p i).2.2.1 := by
    by_cases h : FusionVertex.leg Γ r (L.entryPoint p i).1 = .root
    · rw [ha, if_pos h]
    · rw [ha, if_neg h, (joinPoint_mid (L.entryPoint_side p i)).2.2]
  have hspec := fun l => exists_fusionEntryBundle_eq L T lab hΓ hr ho hv hside l
  have hC : passedCorners L p b.1 r i 0 = fun _ => [] := funext passedCorners_zero
  have hzx : vertexChord L true (joinPoint (L.chord (L.next^[0] (L.entryPoint p i)))) =
      joinPoint (L.entryPoint p i) := by
    rw [vertexChord_joinPoint, L.chord_chord]
    rfl
  simp only [visitState, hroot]
  revert ha hspec
  generalize fusionEntryBundle L T lab hΓ hr ho hv = e
  revert e
  generalize FusionVertex.leg Γ r (L.entryPoint p i).1 = i₀
  intro e ha hs
  rcases i₀ with _ | _ | _
  · obtain ⟨hR, her⟩ := (hs .root).1 rfl
    obtain ⟨hF, hef⟩ := (hs .fst).2 (by decide)
    obtain ⟨hS, hes⟩ := (hs .snd).2 (by decide)
    rw [if_pos rfl] at ha
    have hx' : pointLabel L lab (edgePoint L b.1 (L.entryPoint p i)) = (lab p, false) := by
      rw [ha, pointLabel_entryPoint]
    have h := endVertex_pointEnter_root (pointLabel_joinPoint (L := L) lab)
      (pointLabel_vertexChord lab true) B (involutive_vertexChord true)
      (pointLabel_fusionEnd (L := L) (p := p) (i := i) lab 0) (L.entryPoint p i).2.2.1 hzx hC A X
      (congrArg joinPoint ha) hx' hR hF hS
      (er := (e .root).hom) (ef := (e .fst).hom) (es := (e .snd).hom)
      (her (congrArg (pointObj T) hx').symm) ((hef rfl).trans (Category.id_comp _))
      ((hes rfl).trans (Category.id_comp _))
      (cupAt_comp_crossing B (pointLabel_vertexChord lab true)
        (congrArg Prod.fst (pointLabel_fusionEnd (L := L) (p := p) (i := i) lab 0))
        (involutive_vertexChord true _) (L.entryPoint p i).2.2.1)
    refine (comp_inv_of_smul_eq _ _ _ _ _
      (d := turnPhase B (L.entryPoint p i).2.2.1 (lab p))
      (turnPhase_mul_not B _ _) h).trans ?_
    rw [if_pos rfl]
    rfl
  · obtain ⟨hR, her⟩ := (hs .root).2 (by decide)
    obtain ⟨hF, hef⟩ := (hs .fst).1 rfl
    obtain ⟨hS, hes⟩ := (hs .snd).2 (by decide)
    rw [if_neg (by decide)] at ha
    have hx : pointLabel L lab (edgePoint L b.1 (L.entryPoint p i)) = (lab p, true) := by
      rw [ha, pointLabel_joinPoint, pointLabel_entryPoint]
      rfl
    have h := endVertex_pointEnter_fst (pointLabel_joinPoint (L := L) lab)
      (pointLabel_vertexChord lab true) B
      (pointLabel_fusionEnd (L := L) (p := p) (i := i) lab 0) (L.entryPoint p i).2.2.1
      (hzx.trans ha.symm) hC A X hx hR hF hS
      (er := (e .root).hom) (ef := (e .fst).hom) (es := (e .snd).hom)
      ((her rfl).trans (Category.id_comp _)) (hef (congrArg (pointObj T) hx).symm)
      ((hes rfl).trans (Category.id_comp _))
    refine (comp_inv_of_smul_eq _ _ _ _ _ (one_mul (1 : ℂ)) ((one_smul ℂ _).trans h)).trans ?_
    rw [if_neg (by decide)]
    rfl
  · obtain ⟨hR, her⟩ := (hs .root).2 (by decide)
    obtain ⟨hF, hef⟩ := (hs .fst).2 (by decide)
    obtain ⟨hS, hes⟩ := (hs .snd).1 rfl
    rw [if_neg (by decide)] at ha
    have hx : pointLabel L lab (edgePoint L b.1 (L.entryPoint p i)) = (lab p, true) := by
      rw [ha, pointLabel_joinPoint, pointLabel_entryPoint]
      rfl
    have h := endVertex_pointEnter_snd (pointLabel_joinPoint (L := L) lab)
      (pointLabel_vertexChord lab true) B
      (pointLabel_fusionEnd (L := L) (p := p) (i := i) lab 0) (L.entryPoint p i).2.2.1
      (hzx.trans ha.symm) hC A X hx hR hF hS
      (er := (e .root).hom) (ef := (e .fst).hom) (es := (e .snd).hom)
      ((her rfl).trans (Category.id_comp _)) ((hef rfl).trans (Category.id_comp _))
      (hes (congrArg (pointObj T) hx).symm)
    refine (comp_inv_of_smul_eq _ _ _ _ _ (one_mul (1 : ℂ)) ((one_smul ℂ _).trans h)).trans ?_
    rw [if_neg (by decide)]
    rfl

include hi in
omit hΓ in
/-- The end of the last chord of a visit is among the passed points of the words before it. -/
theorem vertexChord_mem_fusionWord_passed {k : ℕ} (hkv : k < L.visitLength (L.entryPoint p i)) :
    vertexChord L true (joinPoint (L.chord (L.next^[k] (L.entryPoint p i)))) ∈
      (VertexWords.mk (entrySheets L b.1 p (FusionVertex.dart Γ r .root) i)
        (entrySheets L b.1 p (FusionVertex.dart Γ r .fst) i)
        (entrySheets L b.1 p (FusionVertex.dart Γ r .snd) i)
        (passedCorners L p b.1 r i k)).word joinPoint
          (L.next^[k] (L.entryPoint p i)).2.2.1 := by
  classical
  rw [fusionWord_passed L hr ho hi hkv, vertexChord_joinPoint, L.chord_chord, List.mem_filter,
    fusionWords_word b.2 hr ho hi, fusionPassed, joinPoint_joinPoint,
    passedPoint_iterate hi hkv hkv]
  exact ⟨List.mem_map_of_mem (List.mem_filter.2 ⟨mem_hexagonWord.2 ⟨vert_iterate_eq hv hkv, rfl⟩,
    decide_eq_true ((visitOf_eq_iff hi).2 (Or.inl (List.mem_iterate.2 ⟨k, hkv, rfl⟩)))⟩), by simp⟩

/-- The point of the exit is in the sheet of the last chord. -/
theorem edgePoint_exitPoint_sheet {k : ℕ} (hk : k + 1 = L.visitLength (L.entryPoint p i)) :
    (edgePoint L b.1 (L.exitPoint (L.entryPoint p i))).2.2.1 =
      (L.next^[k] (L.entryPoint p i)).2.2.1 := by
  have hz : L.exitPoint (L.entryPoint p i) = L.chord (L.next^[k] (L.entryPoint p i)) := by
    rw [PlaquetteCurves.exitPoint, ← hk, Nat.add_sub_cancel]
  have hzs : (L.chord (L.next^[k] (L.entryPoint p i))).2.1 = false :=
    hz ▸ L.exitPoint_side (L.entryPoint_side p i)
  have hvz : Γ.vert (L.exitPoint (L.entryPoint p i)).1 = Γ.vert r :=
    (congrArg Γ.vert (congrArg Sigma.fst hz)).trans
      ((L.chord_vert _).trans (vert_iterate_eq hv (show k < _ by omega)))
  have ha := edgePoint_of_vert L hΓ hr ho hvz
  by_cases h : FusionVertex.leg Γ r (L.exitPoint (L.entryPoint p i)).1 = .root
  · rw [ha, if_pos h, hz, L.chord_sheet]
  · rw [ha, if_neg h, hz, (joinPoint_mid hzs).2.2, L.chord_sheet]

include hi in
/-- **The end leaves.** The vertex of all passed points with the end, the end moved to the side
of the exit and joined to the exit, is the layer of the visit, with the twist of its last
chord. -/
theorem visitState_leave {k : ℕ} (hk : k + 1 = L.visitLength (L.entryPoint p i)) (A X : T.Obj) :
    letI := B.braidedCategory
    (α_ _ _ _).hom ≫
        entryObj T (lab p) (FusionVertex.leg Γ r (L.exitPoint (L.entryPoint p i)).1) .root ◁
          (capRoot (pointLabel_joinPoint (L := L) lab) B
              (entrySheets L b.1 p (FusionVertex.dart Γ r .root) i)
              (endVertex (pointLabel_joinPoint (L := L) lab) (pointLabel_vertexChord lab true) B
                ⟨entrySheets L b.1 p (FusionVertex.dart Γ r .root) i,
                  entrySheets L b.1 p (FusionVertex.dart Γ r .fst) i,
                  entrySheets L b.1 p (FusionVertex.dart Γ r .snd) i,
                  passedCorners L p b.1 r i k⟩
                (pointLabel_fusionEnd (L := L) (p := p) (i := i) lab k)
                (L.next^[k] (L.entryPoint p i)).2.2.1 A X) ≫
            (place (L.next^[k] (L.entryPoint p i)).2.2.1 (simpleObj T (T.dual (lab p)))
              [wordBundle T (pointLabel L lab)
                  (entrySheets L b.1 p (FusionVertex.dart Γ r .fst) i) ⊗ A,
                wordBundle T (pointLabel L lab)
                  (entrySheets L b.1 p (FusionVertex.dart Γ r .snd) i) ⊗ X]
              (gap (FusionVertex.leg Γ r (L.exitPoint (L.entryPoint p i)).1, true))).hom) ≫
        pointLeave (lab p) (FusionVertex.leg Γ r (L.exitPoint (L.entryPoint p i)).1) _ _ ≫
        (((α_ _ _ _).inv ≫ ((fusionExitBundle L T lab hΓ hr ho hv .fst).hom ▷ _ ≫
            bundleShuffle B (pointLabel L lab) _ _
              ((fusionWords L p b.1 r i).fst)) ▷ A) ⊗ₘ
          ((α_ _ _ _).inv ≫ ((fusionExitBundle L T lab hΓ hr ho hv .snd).hom ▷ _ ≫
            bundleShuffle B (pointLabel L lab) _ _
              ((fusionWords L p b.1 r i).snd)) ▷ X)) =
      (if wordKey L r true (L.next^[k] (L.entryPoint p i)) <
            wordKey L r true (L.chord (L.next^[k] (L.entryPoint p i)))
          then turnPhase B (!(L.next^[k] (L.entryPoint p i)).2.2.1) (lab p) else 1) •
        (((fusionExitBundle L T lab hΓ hr ho hv .root).hom ▷ _ ≫
            bundleShuffle B (pointLabel L lab) _ _ ((fusionWords L p b.1 r i).root)) ▷ (A ⊗ X) ≫
          (wordFamily (pointLabel_joinPoint (L := L) lab) (pointLabel_vertexChord lab true) B
            (fusionWords L p b.1 r i)).app A X) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  classical
  set y := L.next^[k] (L.entryPoint p i) with hy
  have hkv : k < L.visitLength (L.entryPoint p i) := by omega
  have hz : L.exitPoint (L.entryPoint p i) = L.chord y := by
    rw [PlaquetteCurves.exitPoint, ← hk, Nat.add_sub_cancel]
  have hvy : Γ.vert y.1 = Γ.vert r := vert_iterate_eq hv hkv
  have hvz : Γ.vert (L.exitPoint (L.entryPoint p i)).1 = Γ.vert r :=
    (congrArg Γ.vert (congrArg Sigma.fst hz)).trans ((L.chord_vert y).trans hvy)
  have hvi : visitOf L p y = i :=
    (visitOf_eq_iff hi).2 (Or.inl (List.mem_iterate.2 ⟨k, hkv, rfl⟩))
  have hbase := hasCups_fusionWords (L := L) (p := p) (M := M) (T := T) (i := i) b.2 hr ho B lab
  have hlast : passedCorners L p b.1 r i k = (fusionWords L p b.1 r i).corner := by
    rw [show k = L.visitLength (L.entryPoint p i) - 1 by omega]
    exact funext (passedCorners_last hi)
  have hτz : vertexChord L true (joinPoint (L.chord y)) = joinPoint y := by
    rw [vertexChord_joinPoint, L.chord_chord]
  have hY := vertexChord_mem_fusionWord_passed L hr ho hi hv hkv
  have hf := exists_isCups_fusionWord_passed L T lab hr ho hi B hkv
  have hW : (VertexWords.mk (fusionWords L p b.1 r i).root (fusionWords L p b.1 r i).fst
      (fusionWords L p b.1 r i).snd (passedCorners L p b.1 r i k)).HasCups T joinPoint
        (pointLabel_vertexChord lab true) := by
    rw [hlast]
    exact hbase
  have sR := fun top => splits_endSheets (L := L) (d := FusionVertex.dart Γ r .root) b.2 hi top
  have sF := fun top => splits_endSheets (L := L) (d := FusionVertex.dart Γ r .fst) b.2 hi top
  have sS := fun top => splits_endSheets (L := L) (d := FusionVertex.dart Γ r .snd) b.2 hi top
  have ha := edgePoint_of_vert L hΓ hr ho hvz
  have hside := edgePoint_exitPoint_sheet L hΓ hr ho hv hk
  have hspec := fun l => exists_fusionExitBundle_eq L T lab hΓ hr ho hv hside l
  have hlab := pointLabel_fusionEnd (L := L) (p := p) (i := i) lab k
  have hzlab : pointLabel L lab (L.chord y) = (lab p, true) := by
    rw [← joinPoint_joinPoint (L.chord y), pointLabel_joinPoint, hlab]
    rfl
  have hc := cupAt_comp_crossing B (pointLabel_vertexChord lab true)
    (congrArg Prod.fst (pointLabel_fusionEnd (L := L) (p := p) (i := i) lab k))
    (involutive_vertexChord true _) y.2.2.1
  have hidx : ((VertexWords.mk (fusionWords L p b.1 r i).root (fusionWords L p b.1 r i).fst
      (fusionWords L p b.1 r i).snd (passedCorners L p b.1 r i k)).word joinPoint y.2.2.1).idxOf
        (vertexChord L true (joinPoint (L.chord y))) <
      ((VertexWords.mk (fusionWords L p b.1 r i).root (fusionWords L p b.1 r i).fst
        (fusionWords L p b.1 r i).snd (passedCorners L p b.1 r i k)).word joinPoint y.2.2.1).idxOf
          (joinPoint (L.chord y)) ↔
      wordKey L r true y < wordKey L r true (L.chord y) := by
    rw [hτz, hlast]
    exact idxOf_fusionWords_lt_iff b.2 hr ho hi hvy hvi
  rw [show fusionWords L p b.1 r i = VertexWords.mk (fusionWords L p b.1 r i).root
      (fusionWords L p b.1 r i).fst (fusionWords L p b.1 r i).snd
      (passedCorners L p b.1 r i k) by rw [hlast]]
  revert ha hspec
  generalize fusionExitBundle L T lab hΓ hr ho hv = e
  revert e
  generalize FusionVertex.leg Γ r (L.exitPoint (L.entryPoint p i)).1 = o
  intro e ha hs
  rcases o with _ | _ | _
  · obtain ⟨hR, hxr⟩ := (hs .root).1 rfl
    obtain ⟨hF, hxf⟩ := (hs .fst).2 (by decide)
    obtain ⟨hS, hxs⟩ := (hs .snd).2 (by decide)
    rw [if_pos rfl] at ha
    have hx' : pointLabel L lab (edgePoint L b.1 (L.exitPoint (L.entryPoint p i))) =
        (lab p, true) := by
      rw [ha, hz, hzlab]
    have h := endVertex_pointLeave_root (pointLabel_joinPoint (L := L) lab)
      (pointLabel_vertexChord lab true) B (involutive_vertexChord true) hlab y.2.2.1
      (congrArg joinPoint (ha.trans hz)) hx' hR hF hS sR sF sS
      (R' := (fusionWords L p b.1 r i).root) (F' := (fusionWords L p b.1 r i).fst)
      (S' := (fusionWords L p b.1 r i).snd)
      (xr := (e .root).hom) (xf := (e .fst).hom) (xs := (e .snd).hom)
      (hxr (congrArg (pointObj T) hx').symm) ((hxf rfl).trans (Category.id_comp _))
      ((hxs rfl).trans (Category.id_comp _)) hc hY hf hW A X
    exact h.trans (congrArg (· • _) (if_congr hidx rfl rfl))
  · obtain ⟨hR, hxr⟩ := (hs .root).2 (by decide)
    obtain ⟨hF, hxf⟩ := (hs .fst).1 rfl
    obtain ⟨hS, hxs⟩ := (hs .snd).2 (by decide)
    rw [if_neg (by decide)] at ha
    replace ha := ha.trans (congrArg joinPoint hz)
    obtain ⟨hF', hxf'⟩ := exists_singleWords_congr ha rfl hF
      (congrArg (pointObj T) ((congrArg (pointLabel L lab) ha).trans hlab)).symm (e .fst).hom
      (hxf _)
    have h := endVertex_pointLeave_fst (pointLabel_joinPoint (L := L) lab)
      (pointLabel_vertexChord lab true) B (involutive_vertexChord true) hlab y.2.2.1
      hR hF' hS sR sF sS
      (R' := (fusionWords L p b.1 r i).root) (F' := (fusionWords L p b.1 r i).fst)
      (S' := (fusionWords L p b.1 r i).snd)
      (xr := (e .root).hom) (xf := (e .fst).hom) (xs := (e .snd).hom)
      ((hxr rfl).trans (Category.id_comp _)) (hxf' (congrArg (pointObj T) hlab).symm)
      ((hxs rfl).trans (Category.id_comp _)) hc hY hf hW A X
    exact h.trans (congrArg (· • _) (if_congr hidx rfl rfl))
  · obtain ⟨hR, hxr⟩ := (hs .root).2 (by decide)
    obtain ⟨hF, hxf⟩ := (hs .fst).2 (by decide)
    obtain ⟨hS, hxs⟩ := (hs .snd).1 rfl
    rw [if_neg (by decide)] at ha
    replace ha := ha.trans (congrArg joinPoint hz)
    obtain ⟨hS', hxs'⟩ := exists_singleWords_congr ha rfl hS
      (congrArg (pointObj T) ((congrArg (pointLabel L lab) ha).trans hlab)).symm (e .snd).hom
      (hxs _)
    have h := endVertex_pointLeave_snd (pointLabel_joinPoint (L := L) lab)
      (pointLabel_vertexChord lab true) B (involutive_vertexChord true) hlab y.2.2.1
      hR hF hS' sR sF sS
      (R' := (fusionWords L p b.1 r i).root) (F' := (fusionWords L p b.1 r i).fst)
      (S' := (fusionWords L p b.1 r i).snd)
      (xr := (e .root).hom) (xf := (e .fst).hom) (xs := (e .snd).hom)
      ((hxr rfl).trans (Category.id_comp _)) ((hxf rfl).trans (Category.id_comp _))
      (hxs' (congrArg (pointObj T) hlab).symm) hc hY hf hW A X
    exact h.trans (congrArg (· • _) (if_congr hidx rfl rfl))

include hi in
/-- **The layer of a visit at a fusion vertex.** On the bundles of its points it is the string
that undoes the walk of the visit, times the conjugate of the scalar of the visit. -/
theorem visitLayer_fusionVisitFamily
    {w : Walk (FusionVertex.leg Γ r (L.exitPoint (L.entryPoint p i)).1, true)
      (FusionVertex.leg Γ r (L.entryPoint p i).1, true)}
    (hw : (w.steps.map (FusionVertex.mirrorStep Γ r)).reverse =
      (L.visitSteps b (L.entryPoint p i)).filterMap Sum.getLeft?) (A X : T.Obj) :
    (((fusionExitIso L T lab hΓ hr ho hv .root).hom ⊗ₘ
          (fusionEntryIso L T lab hΓ hr ho hv .root).hom) ≫
        combedVisit L b.2 hi T lab B) ▷ (A ⊗ X) ≫
        (visitLayer L T lab B p b.1 r true i).app A X =
      star (turnFactor B (lab p) (L.visitSteps b (L.entryPoint p i)) *
          FusionVertex.walkScalar B (lab p) w * w.phase B (T.dual (lab p))) •
        ((fusionVisitFamily B (lab p) w).app A X ≫
          ((((((fusionExitIso L T lab hΓ hr ho hv .fst).hom ⊗ₘ
              (fusionEntryIso L T lab hΓ hr ho hv .fst).hom) ≫
              combedVisit L b.2 hi T lab B) ≫
              eqToHom (congrArg (fun d => visitBundle L T lab p b.1 d i)
                (show FusionVertex.dart Γ r .fst = Γ.firstLeg b.1 r from (if_pos ho).symm))) ▷ A) ⊗ₘ
            (((((fusionExitIso L T lab hΓ hr ho hv .snd).hom ⊗ₘ
              (fusionEntryIso L T lab hΓ hr ho hv .snd).hom) ≫
              combedVisit L b.2 hi T lab B) ≫
              eqToHom (congrArg (fun d => visitBundle L T lab p b.1 d i)
                (show FusionVertex.dart Γ r .snd = Γ.secondLeg b.1 r from
                  (if_pos ho).symm))) ▷ X))) := by
  let _ : BraidedCategory T.Obj := B.braidedCategory
  classical
  have hx := L.entryPoint_side p i
  obtain ⟨k, hk⟩ : ∃ k, k + 1 = L.visitLength (L.entryPoint p i) :=
    ⟨_, Nat.sub_add_cancel (L.visitLength_spec hx).1⟩
  -- the walk after all chords
  obtain ⟨hsteps, hpos⟩ := prefix_eq_visit (b := b) (r := r) hx hk
  have key : ∀ {Q : Pos} (u : Walk Q (FusionVertex.leg Γ r (L.entryPoint p i).1, true)),
      Q = (FusionVertex.leg Γ r (L.chord (L.next^[k] (L.entryPoint p i))).1,
        !((L.chord (L.next^[k] (L.entryPoint p i))).2.1 &&
          decide ((L.chord (L.next^[k] (L.entryPoint p i))).1 ≠ r))) →
      (u.steps.map (FusionVertex.mirrorStep Γ r)).reverse =
        (L.visitSteps b (L.entryPoint p i)).filterMap Sum.getLeft? →
      pointEnter (lab p) (FusionVertex.leg Γ r (L.entryPoint p i).1) A X ≫
          insMap (simpleObj T (T.dual (lab p)))
            ((fusionEntryBundle L T lab hΓ hr ho hv .fst).hom ▷ A)
            ((fusionEntryBundle L T lab hΓ hr ho hv .snd).hom ▷ X)
            (gap (FusionVertex.leg Γ r (L.entryPoint p i).1, true)) ≫
          (walkHom B (simpleObj T (T.dual (lab p))) _ _ u).inv =
        ((∏ j ∈ Finset.range k,
          (if (L.next^[j] (L.entryPoint p i)).2.1 = true ∨ (L.next^[j] (L.entryPoint p i)).1 = r
            then turnPhase B (L.next^[j] (L.entryPoint p i)).2.2.1 (lab p) else 1) *
          (if wordKey L r true (L.next^[j] (L.entryPoint p i)) <
              wordKey L r true (L.chord (L.next^[j] (L.entryPoint p i)))
            then turnPhase B (!(L.next^[j] (L.entryPoint p i)).2.2.1) (lab p) else 1)) *
          (if (L.next^[k] (L.entryPoint p i)).2.1 = true ∨
              (L.next^[k] (L.entryPoint p i)).1 = r
            then turnPhase B (L.next^[k] (L.entryPoint p i)).2.2.1 (lab p) else 1)) •
          (visitState L T lab hΓ hr ho hv B k A X ≫
            (place (L.next^[k] (L.entryPoint p i)).2.2.1 (simpleObj T (T.dual (lab p)))
              [wordBundle T (pointLabel L lab)
                  (entrySheets L b.1 p (FusionVertex.dart Γ r .fst) i) ⊗ A,
                wordBundle T (pointLabel L lab)
                  (entrySheets L b.1 p (FusionVertex.dart Γ r .snd) i) ⊗ X] (gap Q)).hom) ∧
      turnFactor B (lab p) (L.visitSteps b (L.entryPoint p i)) *
          FusionVertex.walkScalar B (lab p) u * u.phase B (T.dual (lab p)) =
        ∏ j ∈ Finset.range (k + 1),
          (if (L.next^[j] (L.entryPoint p i)).2.1 = true ∨ (L.next^[j] (L.entryPoint p i)).1 = r
            then turnPhase B (L.next^[j] (L.entryPoint p i)).2.2.1 (lab p) else 1) *
          (if wordKey L r true (L.next^[j] (L.entryPoint p i)) <
              wordKey L r true (L.chord (L.next^[j] (L.entryPoint p i)))
            then turnPhase B (!(L.next^[j] (L.entryPoint p i)).2.2.1) (lab p) else 1) := by
    rintro Q u rfl hu
    rw [← hsteps] at hu ⊢
    refine ⟨?_, prefixWalk_scalar B hΓ hr ho hx hv hu (by omega) (lab p)⟩
    refine comp_hom_of_comp_inv_eq _ _ _ _ _
      (pointEnter_comp_walkHom_inv L T lab hΓ hr ho hi hv B
        (fun A X => pointEnter_start L T lab hΓ hr ho hv B A X) (k := k) (by omega) u hu A X)
  obtain ⟨hrun, hscal⟩ := key w hpos.symm hw
  have hG : ∀ l, ((fusionExitIso L T lab hΓ hr ho hv l).hom ⊗ₘ
        (fusionEntryIso L T lab hΓ hr ho hv l).hom) ≫
        combedVisit L b.2 hi T lab B (d := FusionVertex.dart Γ r l) =
      entryObj T (lab p) _ l ◁ (fusionEntryBundle L T lab hΓ hr ho hv l).hom ≫
        (fusionExitBundle L T lab hΓ hr ho hv l).hom ▷ _ ≫
          bundleShuffle B (pointLabel L lab) _ _ _ := fun l => by
    have key : ∀ {X₁ Y₁ Z₁ X₂ Y₂ Z₂ W : T.Obj} (a : X₁ ⟶ Y₁) (c : Y₁ ⟶ Z₁) (a' : X₂ ⟶ Y₂)
        (c' : Y₂ ⟶ Z₂) (f : Z₁ ⊗ Z₂ ⟶ W),
        (a ⊗ₘ a') ≫ (c ⊗ₘ c') ≫ f = X₁ ◁ (a' ≫ c') ≫ (a ≫ c) ▷ Z₂ ≫ f :=
      fun a c a' c' f => by
        rw [tensorHom_comp_tensorHom_assoc, tensorHom_def', Category.assoc]
    exact (congrArg (_ ≫ ·) (combedVisit_eq L b.2 hi T lab B)).trans (key _ _ _ _ _)
  -- the legs of the vertex
  have e₁ : FusionVertex.dart Γ r .fst = Γ.firstLeg b.1 r := (if_pos ho).symm
  have e₂ : FusionVertex.dart Γ r .snd = Γ.secondLeg b.1 r := (if_pos ho).symm
  have hlayer : ∀ (W : VertexWords (Γ.SidePoint L.mid L.corner))
      (hW : W = fusionWords L p b.1 r i) {Y : T.Obj}
      (g : Y ⟶ wordBundle T (pointLabel L lab) (fusionWords L p b.1 r i).root)
      (g' : Y ⟶ wordBundle T (pointLabel L lab) W.root),
      g' = g ≫ eqToHom (congrArg (fun W => wordBundle T (pointLabel L lab) W.root) hW.symm) →
      g' ▷ (A ⊗ X) ≫
          (wordFamily (pointLabel_joinPoint (L := L) lab) (pointLabel_vertexChord lab true) B
            W).app A X =
        g ▷ (A ⊗ X) ≫
          (wordFamily (pointLabel_joinPoint (L := L) lab) (pointLabel_vertexChord lab true) B
            (fusionWords L p b.1 r i)).app A X ≫
          ((eqToHom (congrArg (fun W => wordBundle T (pointLabel L lab) W.fst) hW.symm) ▷ A) ⊗ₘ
            (eqToHom (congrArg (fun W => wordBundle T (pointLabel L lab) W.snd) hW.symm) ▷ X)) := by
    rintro W rfl Y g g' hg
    simp [hg]
  refine (hlayer _ (visitVertex_eq_fusionWords ho) _ _
    ((hG .root).trans (Category.comp_id _).symm)).trans ?_
  refine (Category.assoc _ _ _).symm.trans
    ((smul_comp_leg_maps _ (𝟙 _) _ _ _ _ _ _ _ ?_ (hG .fst) (hG .snd)).trans
    (congrArg (_ • ·) (congrArg (· ≫ _) (Category.id_comp _))))
  refine (smul_layer_eq _ _ _ _ _ _ _ _
    (fusionVisitFamily_app_comp B (lab p) w _ _ _ _ A X) hrun
    (visitState_leave L T lab hΓ hr ho hi hv B hk A X) ?_).trans
    (congrArg (_ • ·) (Category.id_comp _).symm)
  have hu : ∀ (t : Bool) (q : Prop) [Decidable q],
      star (if q then turnPhase B t (lab p) else 1) * (if q then turnPhase B t (lab p) else 1) =
        1 := by
    intro t q _
    split_ifs
    exacts [(mul_comm _ _).trans (turnPhase_mul_star B t _), by simp]
  rw [hscal, mul_assoc (∏ j ∈ Finset.range k, _), ← Finset.prod_range_succ, star_prod,
    ← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun j _ => by rw [star_mul', mul_mul_mul_comm, hu, hu, one_mul]

end LatticeConjectures.Modular
