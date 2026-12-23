import Canon.Lemmas.InfinityCat.CoCartesianInvertible
import Canon.Lemmas.InfinityCat.ConstantDiagramColimit
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.CartesianPoint
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.TransportLink
import Canon.Lemmas.InfinityCat.UniversalArrowInitial
import Canon.Lemmas.InfinityCat.UniversalArrowProducts

/-!
# The pointwise criterion at a transport with a universal arrow

Let `α` be an arrow of `K` with a point `w` of `Z` over its end, and `F` the transport of the
fibre at the start of `α` to that at its end.  Composition with a map out of pairs that composes
with `ε` sends an arrow out of the value of `a` at the start to the composite of its transport
with `ε` at `w`.  So it is a weak equivalence as soon as `ε` at `w`, read as an arrow to the
transport of the value of `a`, is a universal arrow to `F`.

## Main results

* `InfinityCat.sectionArrows.exists_pointIso`: arrows at a point are a mapping space of a fibre.
* `InfinityCat.MapSpace.exists_postcomp_isWeakEquivalence`: composition with an invertible edge.
* `InfinityCat.isWeakEquivalence_pairsPush_of_transport`: the criterion.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet.ArrowRetraction

noncomputable section

namespace InfinityCat

/-- A map out of a point is constant. -/
theorem exists_eq_const {X : SSet.{u}} (f : Δ[0] ⟶ X) : ∃ x : X _⦋0⦌, f = SSet.const x :=
  ⟨_, (SSet.yonedaEquiv.symm_apply_apply f).symm.trans (yonedaEquiv_symm_zero _)⟩

/-- The value of a map at a vertex, from the composite with that vertex. -/
theorem app_eq_of_const_comp {X Y : SSet.{u}} {v : X _⦋0⦌} {f : X ⟶ Y} {y : Y _⦋0⦌}
    (h : (SSet.const v : Δ[0] ⟶ X) ≫ f = SSet.const y) : f.app _ v = y := by
  have h' := congrArg (fun g : (Δ[0] : SSet.{u}) ⟶ Y =>
    g.app _ (stdSimplex.obj₀Equiv.symm 0)) h
  rw [const_comp] at h'
  exact ((const_app_vertex _ _).symm.trans h').trans (const_app_vertex _ _)

/-- The ends of the swapped cylinder. -/
theorem ι_braiding (X : SSet.{u}) :
    (ι₀ : X ⟶ X ⊗ Δ[1]) ≫ (β_ X Δ[1]).hom = endIncl 0 X ∧
      (ι₁ : X ⟶ X ⊗ Δ[1]) ≫ (β_ X Δ[1]).hom = endIncl 1 X :=
  ⟨lift_braiding_hom _ _, lift_braiding_hom _ _⟩

/-- A vertex of a fibre lies over its point. -/
theorem app_fibre_vertex {X S : SSet.{u}} {q : X ⟶ S} {s : S _⦋0⦌}
    (A : (fibre q s : SSet.{u}) _⦋0⦌) : q.app _ A.1 = s :=
  (congrArg (fun f : (fibre q s : SSet.{u}) ⟶ S => f.app _ A) (fibre_ι_comp q s)).trans
    (const_app_vertex _ _)

namespace sectionArrows
variable {E S K : SSet.{u}} {q : E ⟶ S} {a b : K ⟶ E}

variable (q a b) in
/-- The evaluation of families of arrows at a point. -/
abbrev pointEval (j : Δ[0] ⟶ K) : mapOver j (proj q a b) ⟶ sectionArrows q a b :=
  lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ mapOver.ev j (proj q a b)

/-- **Arrows at a point are the mapping space of the fibre there.** -/
theorem exists_pointIso {s : S _⦋0⦌} (j : Δ[0] ⟶ K) (A B : (fibre q s : SSet.{u}) _⦋0⦌)
    (hA : j ≫ a = SSet.const A.1) (hB : j ≫ b = SSet.const B.1) :
    ∃ I : mapOver j (proj q a b) ⟶ SSet.mapSpace (fibre q s : SSet.{u}) A B, IsIso I ∧
      MapSpace.family I ≫ (fibre q s).ι = (β_ _ _).hom ≫ arrow (pointEval q a b j) := by
  have hAs : q.app _ A.1 = s := app_fibre_vertex A
  let P := mapOver j (proj q a b)
  let H : P ⊗ Δ[1] ⟶ E := (β_ _ _).hom ≫ arrow (pointEval q a b j)
  have hev : pointEval q a b j ≫ proj q a b = stdSimplex.isTerminalObj₀.from _ ≫ j := by
    rw [Category.assoc, mapOver.ev_comp, lift_fst_assoc]
  have hH : H ≫ q = SSet.const s := by
    simp only [H, Category.assoc, arrow_comp_proj, reassoc_of% hev, reassoc_of% hA, comp_const,
      const_comp, hAs]
  obtain ⟨I, hI⟩ := MapSpace.exists_family_eq (a := A) (b := B)
    (Subcomplex.lift H (range_le_fibre q s _ hH))
    (by
      rw [← cancel_mono (fibre q s).ι, Category.assoc, Subcomplex.lift_ι, const_comp]
      simp only [H]
      rw [← Category.assoc]
      rw [(ι_braiding P).1]
      refine (endIncl_zero_arrow _).trans ?_
      rw [← Category.assoc, hev, Category.assoc, hA, comp_const]
      rfl)
    (by
      rw [← cancel_mono (fibre q s).ι, Category.assoc, Subcomplex.lift_ι, const_comp]
      simp only [H]
      rw [← Category.assoc]
      rw [(ι_braiding P).2]
      refine (endIncl_one_arrow _).trans ?_
      rw [← Category.assoc, hev, Category.assoc, hB, comp_const]
      rfl)
  let N := SSet.mapSpace (fibre q s : SSet.{u}) A B
  let c : (Δ[1] : SSet.{u}) ⊗ N ⟶ E :=
    (β_ _ _).hom ≫ MapSpace.family (𝟙 N) ≫ (fibre q s).ι
  obtain ⟨J, hJ⟩ := exists_curry (q := q) (a := a) (b := b) j
    ((Δ[1] : SSet.{u}) ◁ snd Δ[0] N ≫ c)
    (by
      simp only [c, endIncl, lift_whiskerLeft_assoc, Category.id_comp, lift_braiding_hom_assoc]
      rw [show lift (snd Δ[0] N) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) =
        snd _ _ ≫ ι₀ from CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [comp_const]),
        Category.assoc, MapSpace.ι₀_family_assoc, hA]
      simp only [const_comp, comp_const]
      rfl)
    (by
      simp only [c, endIncl, lift_whiskerLeft_assoc, Category.id_comp, lift_braiding_hom_assoc]
      rw [show lift (snd Δ[0] N) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) =
        snd _ _ ≫ ι₁ from CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp [comp_const]),
        Category.assoc, MapSpace.ι₁_family_assoc, hB]
      simp only [const_comp, comp_const]
      rfl)
    (by
      simp only [c, Category.assoc, fibre_ι_comp, comp_const, reassoc_of% hA, const_comp, hAs])
  have hI' : MapSpace.family I ≫ (fibre q s).ι = H := by rw [hI, Subcomplex.lift_ι]
  refine ⟨I, ⟨J, mapOver_hom_ext ?_, MapSpace.hom_ext_family ?_⟩, hI'⟩
  · rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, arrow_comp, hJ]
    simp only [c]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, whiskerLeft_snd,
      MonoidalCategory.whiskerLeft_comp_assoc, BraidedCategory.braiding_naturality_right_assoc,
      ← Category.assoc (I ▷ _), ← MapSpace.family_comp, Category.comp_id, hI']
    simp only [H]
    rw [SymmetricCategory.symmetry_assoc, ← arrow_comp, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]
    refine congrArg arrow ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ mapOver.ev j (proj q a b)) ?_).trans
      (Category.id_comp _))
    exact CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) (by simp)
  · rw [← cancel_mono (fibre q s).ι, MapSpace.family_comp, Category.assoc, hI']
    simp only [H]
    rw [BraidedCategory.braiding_naturality_left_assoc, ← arrow_comp]
    have e : J ≫ pointEval q a b j = lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫
        (Δ[0] ◁ J) ≫ mapOver.ev j (proj q a b) := by
      rw [comp_lift_assoc, lift_whiskerLeft_assoc, Category.id_comp, Category.comp_id]
      congr 1
    rw [e, arrow_comp, hJ]
    simp only [c]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, lift_snd, MonoidalCategory.whiskerLeft_id,
      Category.id_comp, SymmetricCategory.symmetry_assoc]

end sectionArrows

namespace MapSpace

variable {S : SSet.{u}} [Quasicategory S]

/-- Composition with an invertible edge is a weak equivalence of mapping spaces. -/
theorem exists_postcomp_isWeakEquivalence (a : S _⦋0⦌) {y z : S _⦋0⦌} {v : Edge y z}
    (hv : Nonempty v.InvStruct) :
    ∃ g : SSet.mapSpace S a y ⟶ SSet.mapSpace S a z, HigherCat.IsWeakEquivalence g ∧
      ∀ {M : SSet.{u}} (χ : M ⟶ SSet.mapSpace S a y), cls (χ ≫ g) = cls χ ≫ constCls M v := by
  obtain ⟨I⟩ := hv
  obtain ⟨g, hg⟩ := exists_postcomp a v
  obtain ⟨f, hf⟩ := exists_postcomp a I.inv
  refine ⟨g, HigherCat.isWeakEquivalence_of_homotopyInverse g f (homotopyClass_mk_eq ?_)
    (homotopyClass_mk_eq ?_), hg⟩
  · have e := hg (𝟙 _)
    rw [Category.id_comp] at e
    rw [hf, e, Category.assoc, constCls_comp I.homInvId, constCls_id, Category.comp_id]
  · have e := hf (𝟙 _)
    rw [Category.id_comp] at e
    rw [hg, e, Category.assoc, constCls_comp I.invHomId, constCls_id, Category.comp_id]

end MapSpace

open sectionArrows mappingFibration

variable {E S K Z : SSet.{u}} {q : E ⟶ S} {a b : K ⟶ E} {a' N : Z ⟶ E} {z : Z ⟶ K}

/-- **The pointwise criterion at a transport.**  Let `T` transport the fibre at the start of `α`
along the image of `α`, with end `F`, and let `L` link the transport of the value of `a` with the
value of `a` along `α`.  If the arrow of `ε` at `w` is, after the end of `L`, a universal arrow
to `F`, then composition with the map out of pairs is a weak equivalence from maps out of `α`,
read at its end and `w`. -/
theorem isWeakEquivalence_pairsPush_of_transport [Quasicategory S] (hq : IsCoCartesianFibration q)
    (hab : a ≫ q = b ≫ q) (ha : ∀ e : K _⦋1⦌, IsCoCartesianEdge q (a.app _ e))
    (hb : ∀ e : K _⦋1⦌, IsCoCartesianEdge q (b.app _ e)) (hN : z ≫ b = N) {ε : Z ⊗ Δ[1] ⟶ E}
    (c : pullback (proj q a b) z ⟶ sectionArrows q a' N)
    (hc : c ≫ proj q a' N = pullback.snd _ z) {P : pullback (proj q a b) z ⊗ Δ[2] ⟶ E}
    (hPq : P ≫ q = fst _ _ ≫ pullback.snd _ z ≫ z ≫ a ≫ q)
    (hP₂ : (_ ◁ stdSimplex.δ 2) ≫ P = pullback.snd _ z ▷ Δ[1] ≫ ε)
    (hP₀ : (_ ◁ stdSimplex.δ 0) ≫ P = (β_ _ Δ[1]).hom ≫ arrow (pullback.fst (proj q a b) z))
    (hP₁ : (_ ◁ stdSimplex.δ 1) ≫ P = (β_ _ Δ[1]).hom ≫ arrow c)
    (α : (Δ[0] : SSet.{u}) ⊗ Δ[1] ⟶ K) (w : Δ[0] ⟶ Z) (hw : ι₁ ≫ α = w ≫ z)
    {s s' : S _⦋0⦌} (T : (fibre q s : SSet.{u}) ⊗ Δ[1] ⟶ E)
    (hT : T ≫ q = snd _ _ ≫ lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ α ≫ a ≫ q)
    (hT₀ : ι₀ ≫ T = (fibre q s).ι)
    (hTc : ∀ x : (fibre q s : SSet.{u}) _⦋0⦌,
      IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ T)))
    (F : (fibre q s : SSet.{u}) ⟶ (fibre q s' : SSet.{u})) (hF : F ≫ (fibre q s').ι = ι₁ ≫ T)
    {A : (fibre q s : SSet.{u}) _⦋0⦌} {X D : (fibre q s' : SSet.{u}) _⦋0⦌}
    (hA : ι₀ ≫ α ≫ a = SSet.const A.1) (hX : w ≫ a' = SSet.const X.1)
    (hD : w ≫ z ≫ a = SSet.const D.1) (η : Edge X D)
    (hη : η.edge.1 = SSet.yonedaEquiv
      (lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ w ▷ Δ[1] ≫ ε))
    (L : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ E)
    (hL : IsTransportLink q (lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ α ≫ a ≫ q)
      (lift (SSet.const A) (𝟙 Δ[1]) ≫ T)
      (lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ α ≫ a) L)
    (θ : Edge (F.app _ A) D) (hθ : θ.edge.1 = SSet.yonedaEquiv (ι₁ ≫ L))
    (e : Edge X (F.app _ A)) (he : IsUniversalArrow F e) (t : Edge.CompStruct e θ η) :
    HigherCat.IsWeakEquivalence (pairsPush c hc (Over.mk α) ≫
      mapOver.precomp (pullback.lift ι₁ w hw) (pullback.lift_snd _ _ _) (proj q a' N)) := by
  have := hq.1
  have : Quasicategory E := quasicategory_of_innerFibration q
  have : Quasicategory (fibre q s : SSet.{u}) := quasicategory_fibre _ _
  have : Quasicategory (fibre q s' : SSet.{u}) := quasicategory_fibre _ _
  let γ : (Δ[1] : SSet.{u}) ⟶ (Δ[0] : SSet.{u}) ⊗ Δ[1] :=
    lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _)
  let g : (Δ[1] : SSet.{u}) ⟶ S := γ ≫ α ≫ a ≫ q
  let o : ∀ i : Fin 2, (Δ[0] : SSet.{u}) ⟶ Δ[1] := fun i =>
    SSet.const (stdSimplex.obj₀Equiv.symm i)
  have hoγ : o 0 ≫ γ = ι₀ ∧ o 1 ≫ γ = ι₁ := by
    constructor <;>
      exact CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
        (by simp [o, γ])
  have hAs : q.app _ A.1 = s := app_fibre_vertex A
  have hDs : q.app _ D.1 = s' := app_fibre_vertex D
  -- the values of `b`
  obtain ⟨β₀, hβ₀⟩ : ∃ v : E _⦋0⦌, ι₀ ≫ α ≫ b = SSet.const v := exists_eq_const _
  obtain ⟨β₁, hβ₁⟩ : ∃ v : E _⦋0⦌, w ≫ N = SSet.const v := exists_eq_const _
  have hmem : ∀ {r : S _⦋0⦌} {v : E _⦋0⦌}, (SSet.const v : Δ[0] ⟶ E) ≫ q = SSet.const r →
      v ∈ (fibre q r).obj _ := fun {r v} h =>
    range_le_fibre q r _ h _ ⟨stdSimplex.obj₀Equiv.symm 0, const_app_vertex _ _⟩
  let B : (fibre q s : SSet.{u}) _⦋0⦌ := ⟨β₀, hmem (by
    rw [← hβ₀, Category.assoc, Category.assoc, ← hab, ← Category.assoc α, ← Category.assoc,
      hA, const_comp, hAs])⟩
  let B' : (fibre q s' : SSet.{u}) _⦋0⦌ := ⟨β₁, hmem (by
    rw [← hβ₁, ← hN, Category.assoc, Category.assoc, ← hab, ← Category.assoc z,
      ← Category.assoc w, hD, const_comp, hDs])⟩
  have hB : ι₀ ≫ α ≫ b = SSet.const B.1 := hβ₀
  have hB' : w ≫ N = SSet.const B'.1 := hβ₁
  -- the link at the value of `b`
  let l : Fin 2 → (Δ[1] ⟶ E) := fun i => lift (SSet.const (![A, B] i)) (𝟙 Δ[1]) ≫ T
  let l' : Fin 2 → (Δ[1] ⟶ E) := fun i => γ ≫ α ≫ ![a, b] i
  have hl₀ : ∀ i, (l' i).app _ (stdSimplex.obj₀Equiv.symm 0) =
      (l i).app _ (stdSimplex.obj₀Equiv.symm 0) := fun i => by
    have e₁ : o 0 ≫ l i = SSet.const (![A, B] i).1 := by
      simp only [l, o, comp_lift_assoc, comp_const, Category.comp_id]
      rw [show lift (SSet.const (![A, B] i)) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) =
        (SSet.const (![A, B] i) : Δ[0] ⟶ _) ≫ ι₀ from
          CartesianMonoidalCategory.hom_ext _ _ (by rw [lift_fst, Category.assoc, ι₀_fst, Category.comp_id])
            (by rw [lift_snd, Category.assoc, ι₀_snd, comp_const]),
        Category.assoc, hT₀, const_comp]
      rfl
    have e₂ : o 0 ≫ l' i = SSet.const (![A, B] i).1 := by
      simp only [l']
      rw [← Category.assoc, hoγ.1]
      fin_cases i
      exacts [hA, hB]
    have h := congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ E =>
      f.app _ (stdSimplex.obj₀Equiv.symm 0)) (e₂.trans e₁.symm)
    exact h
  have hlq : ∀ i, l i ≫ q = g ∧ l' i ≫ q = g := fun i => by
    refine ⟨?_, ?_⟩
    · simp only [l, Category.assoc, hT, lift_snd_assoc, Category.id_comp]
      rfl
    · simp only [l', g, Category.assoc]
      fin_cases i
      · rfl
      · exact congrArg (fun x => γ ≫ α ≫ x) hab.symm
  have hlc : ∀ i, IsCoCartesianEdge q (SSet.yonedaEquiv (l i)) ∧
      IsCoCartesianEdge q (SSet.yonedaEquiv (l' i)) := fun i => by
    refine ⟨hTc _, ?_⟩
    simp only [l', ← Category.assoc, SSet.yonedaEquiv_comp]
    fin_cases i
    exacts [ha _, hb _]
  obtain ⟨Lb, hLb, hLbi⟩ := hq.exists_transportLink g (l 1) (l' 1) (hlq 1).1 (hlq 1).2 (hl₀ 1)
    (hlc 1).1 (hlc 1).2
  -- the family of transports
  let Q := mapOver α (proj q a b)
  let Y := mapOver.precomp (ι₀ : Δ[0] ⟶ (Δ[0] : SSet.{u}) ⊗ Δ[1]) (rfl : ι₀ ≫ α = ι₀ ≫ α)
    (proj q a b)
  obtain ⟨I₀, hI₀, hI₀e⟩ := exists_pointIso (q := q) (a := a) (b := b) (ι₀ ≫ α) A B
    ((Category.assoc _ _ _).trans hA) ((Category.assoc _ _ _).trans hB)
  let φ₀ : Q ⟶ SSet.mapSpace (fibre q s : SSet.{u}) A B := Y ≫ I₀
  let at₀ : Q ⟶ ((Δ[0] : SSet.{u}) ⊗ Δ[1]) ⊗ Q :=
    lift (stdSimplex.isTerminalObj₀.from _ ≫ ι₀) (𝟙 _)
  let at₁ : Q ⟶ ((Δ[0] : SSet.{u}) ⊗ Δ[1]) ⊗ Q :=
    lift (stdSimplex.isTerminalObj₀.from _ ≫ ι₁) (𝟙 _)
  let m := mapOver.ev α (proj q a b)
  let σr : ((Δ[1] : SSet.{u}) ⊗ Q) ⊗ Δ[1] ⟶ Δ[1] ⊗ (((Δ[0] : SSet.{u}) ⊗ Δ[1]) ⊗ Q) :=
    lift (fst _ _ ≫ fst _ _)
      (lift (lift (stdSimplex.isTerminalObj₀.from _) (snd _ _)) (fst _ _ ≫ snd _ _))
  let h : ((Δ[1] : SSet.{u}) ⊗ Q) ⊗ Δ[1] ⟶ E := ((β_ _ _).hom ≫ MapSpace.family φ₀) ▷ Δ[1] ≫ T
  let h' : ((Δ[1] : SSet.{u}) ⊗ Q) ⊗ Δ[1] ⟶ E := σr ≫ arrow m
  have hφ₀ : MapSpace.family φ₀ ≫ (fibre q s).ι = (β_ _ _).hom ≫ arrow (at₀ ≫ m) := by
    simp only [φ₀]
    rw [MapSpace.family_comp, Category.assoc, hI₀e,
      BraidedCategory.braiding_naturality_left_assoc, ← arrow_comp]
    refine congrArg (fun x => (β_ _ _).hom ≫ arrow x) ?_
    simp only [pointEval, Y, at₀, m]
    rw [comp_lift_assoc, Category.comp_id]
    refine (congrArg (lift (Y ≫ stdSimplex.isTerminalObj₀.from _) Y ≫ ·) rfl).trans ?_
    rw [show lift (Y ≫ stdSimplex.isTerminalObj₀.from _) Y =
        lift (stdSimplex.isTerminalObj₀.from Q) (𝟙 Q) ≫ Δ[0] ◁ Y from by
      rw [lift_whiskerLeft, Category.id_comp]
      congr 1, Category.assoc, mapOver.whiskerLeft_precomp_ev, ← Category.assoc,
      lift_whiskerRight]
  have hh₀ : ι₀ ≫ h' = ι₀ ≫ h := by
    simp only [h]
    rw [ι₀_comp_assoc, hT₀, Category.assoc, hφ₀, SymmetricCategory.symmetry_assoc, arrow_comp]
    simp only [h', ← Category.assoc]
    refine congrArg (· ≫ arrow m) ?_
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp [σr]) ?_
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp [σr, at₀])
    refine CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    simp [σr, at₀, comp_const]
  have hends : ∀ i, endIncl i Q ▷ Δ[1] ≫ h = snd _ _ ≫ l i ∧
      endIncl i Q ▷ Δ[1] ≫ h' = snd _ _ ≫ l' i := fun i => by
    refine ⟨?_, ?_⟩
    · have e : endIncl i Q ≫ (β_ _ _).hom ≫ MapSpace.family φ₀ = SSet.const (![A, B] i) := by
        rw [← Category.assoc, lift_braiding_hom]
        fin_cases i
        exacts [MapSpace.ι₀_family φ₀, MapSpace.ι₁_family φ₀]
      simp only [h, l]
      rw [← comp_whiskerRight_assoc, e, ← Category.assoc (snd _ _)]
      refine congrArg (· ≫ T) ?_
      exact CartesianMonoidalCategory.hom_ext _ _ (by simp [comp_const]) (by simp)
    · let r : Q ⊗ Δ[1] ⟶ ((Δ[0] : SSet.{u}) ⊗ Δ[1]) ⊗ Q :=
        lift (snd _ _ ≫ γ) (fst _ _)
      have e : endIncl i Q ▷ Δ[1] ≫ σr = r ≫ endIncl i _ := by
        refine CartesianMonoidalCategory.hom_ext _ _ (by simp [σr, comp_const]) ?_
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp [σr, r])
        exact CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
          (by simp [σr, r, γ])
      simp only [h', l']
      rw [reassoc_of% e]
      fin_cases i
      · refine (congrArg (r ≫ ·) (endIncl_zero_arrow m)).trans ?_
        simp only [r, m, reassoc_of% mapOver.ev_comp]
        rfl
      · refine (congrArg (r ≫ ·) (endIncl_one_arrow m)).trans ?_
        simp only [r, m, reassoc_of% mapOver.ev_comp]
        rfl
  obtain ⟨C, hCq, hC₀, hC₁, hCe⟩ := hq.exists_square_of_links (g := g) h h'
    (by
      simp only [h, Category.assoc, hT, whiskerRight_snd_assoc]
      rfl)
    (by
      simp only [h', m, σr, g, γ, Category.assoc, arrow_comp_proj, reassoc_of% mapOver.ev_comp,
        lift_snd_assoc]
      simp only [← Category.assoc]
      refine congrArg (fun x => ((x ≫ α) ≫ a) ≫ q) ?_
      exact CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
        (by simp only [Category.assoc, lift_snd]; exact (lift_fst_assoc _ _ _).trans (lift_snd _ _)))
    hh₀ l l' (fun i => (hends i).1) (fun i => (hends i).2) (fun i => (hlc i).1)
    (fun i => (hlc i).2) ![L, Lb] (fun i => by fin_cases i; exacts [hL, hLb])
  have hs' : g.app _ (stdSimplex.obj₀Equiv.symm 1) = s' := by
    rw [← hDs]
    have h := congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ E => f.app _ (stdSimplex.obj₀Equiv.symm 0)) hD
    refine Eq.trans ?_ (congrArg (q.app _) (h.trans (const_app_vertex _ _)))
    have h₁ : o 1 ≫ γ ≫ α = w ≫ z := by rw [← Category.assoc, hoγ.2, hw]
    exact congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ K =>
      q.app _ (a.app _ (f.app _ (stdSimplex.obj₀Equiv.symm 0)))) h₁
  rw [hs'] at hCq
  -- the end of the link at the value of `b` is invertible in the fibre
  have hLb₀ : o 0 ≫ ι₁ ≫ Lb = SSet.const (F.app _ B).1 ∧
      o 1 ≫ ι₁ ≫ Lb = SSet.const B'.1 := by
    have e : ∀ i, o i ≫ ι₁ ≫ Lb = o 1 ≫ endIncl i (Δ[1] : SSet.{u}) ≫ Lb := fun i => by
      rw [← Category.assoc, ← Category.assoc (o 1)]
      refine congrArg (· ≫ Lb) ?_
      exact CartesianMonoidalCategory.hom_ext _ _
        (by simp only [o, Category.assoc, ι₁_fst, lift_fst, comp_const, Category.comp_id])
        (by simp only [o, Category.assoc, ι₁_snd, lift_snd, comp_const, Category.comp_id])
    refine ⟨?_, ?_⟩
    · rw [e, hLb.2.2.1]
      simp only [l, o, comp_lift_assoc, comp_const, Category.comp_id]
      rw [show lift (SSet.const (![A, B] 1)) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) =
        (SSet.const B : Δ[0] ⟶ _) ≫ ι₁ from
          CartesianMonoidalCategory.hom_ext _ _ (by rw [lift_fst, Category.assoc, ι₁_fst, Category.comp_id]; rfl)
            (by rw [lift_snd, Category.assoc, ι₁_snd, comp_const]),
        Category.assoc, ← hF, ← Category.assoc, const_comp, const_comp]
      all_goals rfl
    · rw [e, hLb.2.2.2]
      simp only [l']
      rw [← Category.assoc, hoγ.2, reassoc_of% hw]
      refine Eq.trans ?_ hB'
      rw [← hN]
      rfl
  have hLbq : (ι₁ ≫ Lb) ≫ q = SSet.const s' := by rw [hLb.ι₁_comp, hs']
  let θe : (fibre q s' : SSet.{u}) _⦋1⦌ :=
    SSet.yonedaEquiv (Subcomplex.lift (ι₁ ≫ Lb) (range_le_fibre q s' _ hLbq))
  have hθe : θe.1 = SSet.yonedaEquiv (ι₁ ≫ Lb) := rfl
  have hv : ∀ i, ((fibre q s' : SSet.{u}).δ i.rev θe).1 =
      (ι₁ ≫ Lb).app _ (stdSimplex.obj₀Equiv.symm i) := fun i => by
    change E.δ i.rev θe.1 = _
    rw [hθe]
    fin_cases i
    · exact (yonedaEquiv_symm_app_zero _).symm.trans
        (by rw [Equiv.symm_apply_apply]; rfl)
    · exact (yonedaEquiv_symm_app_one _).symm.trans
        (by rw [Equiv.symm_apply_apply]; rfl)
  let θb : Edge (F.app _ B) B' := Edge.mk θe
    (Subtype.ext ((hv 0).trans (app_eq_of_const_comp hLb₀.1)))
    (Subtype.ext ((hv 1).trans (app_eq_of_const_comp hLb₀.2)))
  have hθb : Nonempty θb.InvStruct := by
    refine IsCoCartesianEdge.invStruct_fibre θb ?_
    obtain ⟨I⟩ := hLbi
    exact isCoCartesianEdge_of_isInvertibleEdge hq.1
      (Edge.mk' (SSet.yonedaEquiv (ι₁ ≫ Lb))) ⟨I⟩
  -- classes in the homotopy category of maps to the end fibre
  let Cf : (Δ[1] : SSet.{u}) ⊗ ((Δ[1] : SSet.{u}) ⊗ Q) ⟶ (fibre q s' : SSet.{u}) :=
    Subcomplex.lift C (range_le_fibre q s' _ hCq)
  let φsq : (Q ⊗ Δ[1]) ⊗ Δ[1] ⟶ (fibre q s' : SSet.{u}) :=
    lift (snd _ _) (lift (fst _ _ ≫ snd _ _) (fst _ _ ≫ fst _ _)) ≫ Cf
  let δf : Q ⊗ Δ[1] ⟶ (fibre q s' : SSet.{u}) := ι₁ ≫ φsq
  have hCf : Cf ≫ (fibre q s').ι = C := Subcomplex.lift_ι _ _
  have hφsq₀ : ι₀ ≫ φsq = MapSpace.family φ₀ ≫ F := by
    rw [← cancel_mono (fibre q s').ι]
    simp only [φsq, Category.assoc, hCf, hF]
    rw [← Category.assoc ι₀, show ι₀ ≫ lift (snd _ _) (lift (fst _ _ ≫ snd _ _)
        (fst (Q ⊗ Δ[1]) Δ[1] ≫ fst _ _)) = (β_ _ _).hom ≫ endIncl 0 _ from
      CartesianMonoidalCategory.hom_ext _ _ (by simp [comp_const])
        (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)),
      Category.assoc, hC₀]
    simp only [h]
    rw [ι₁_comp_assoc, Category.assoc, SymmetricCategory.symmetry_assoc]
  have hδf : δf ≫ (fibre q s').ι = (β_ _ _).hom ≫ arrow (at₁ ≫ m) := by
    simp only [δf, φsq, Category.assoc, hCf]
    rw [← Category.assoc ι₁, show ι₁ ≫ lift (snd _ _) (lift (fst _ _ ≫ snd _ _)
        (fst (Q ⊗ Δ[1]) Δ[1] ≫ fst _ _)) = (β_ _ _).hom ≫ endIncl 1 _ from
      CartesianMonoidalCategory.hom_ext _ _ (by simp [comp_const])
        (CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)),
      Category.assoc, hC₁, arrow_comp]
    simp only [h']
    refine congrArg ((β_ _ _).hom ≫ ·) ?_
    rw [← Category.assoc]
    refine congrArg (· ≫ arrow m) ?_
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp [σr]) ?_
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ (by simp [σr, at₁])
    refine CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _) ?_
    simp [σr, at₁, comp_const]
  have hside : ∀ (i : Fin 2) (χ : (Δ[1] : SSet.{u}) ⟶ (fibre q s' : SSet.{u})),
      χ ≫ (fibre q s').ι = ι₁ ≫ ![L, Lb] i →
      lift (𝟙 Q) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ▷ Δ[1] ≫ φsq =
        snd _ _ ≫ χ := fun i χ hχ => by
    rw [← cancel_mono (fibre q s').ι]
    simp only [φsq, Category.assoc, hCf, hχ]
    rw [← Category.assoc (lift _ _ ▷ _), show lift (𝟙 Q) (SSet.const
        (stdSimplex.obj₀Equiv.symm i)) ▷ Δ[1] ≫ lift (snd _ _) (lift (fst _ _ ≫ snd _ _)
        (fst (Q ⊗ Δ[1]) Δ[1] ≫ fst _ _)) = (β_ _ _).hom ≫ Δ[1] ◁ endIncl i Q from
      CartesianMonoidalCategory.hom_ext _ _ (by simp)
        (CartesianMonoidalCategory.hom_ext _ _ (by simp [comp_const]) (by simp)),
      Category.assoc, hCe, braiding_hom_fst_assoc]
  have hedge : ∀ {x y : (fibre q s' : SSet.{u}) _⦋0⦌} (v : Edge x y) (χ : Δ[1] ⟶ E),
      v.edge.1 = SSet.yonedaEquiv χ →
        SSet.yonedaEquiv.symm v.edge ≫ (fibre q s').ι = χ := fun v χ h => by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact h
  have hsideA := hside 0 _ (hedge θ _ hθ)
  have hsideB := hside 1 _ (hedge θb _ hθe)
  have hδ₀ : ι₀ ≫ δf = SSet.const D := by
    rw [← cancel_mono (fibre q s').ι, Category.assoc, hδf, const_comp, ← Category.assoc,
      (ι_braiding Q).1]
    refine (endIncl_zero_arrow _).trans ?_
    simp only [at₁, m, Category.assoc, reassoc_of% mapOver.ev_comp]
    refine (lift_fst_assoc _ _ _).trans ?_
    rw [Category.assoc, reassoc_of% hw, hD, comp_const]
    rfl
  have hδ₁ : ι₁ ≫ δf = SSet.const B' := by
    rw [← cancel_mono (fibre q s').ι, Category.assoc, hδf, const_comp, ← Category.assoc,
      (ι_braiding Q).2]
    refine (endIncl_one_arrow _).trans ?_
    simp only [at₁, m, Category.assoc, reassoc_of% mapOver.ev_comp]
    refine (lift_fst_assoc _ _ _).trans ?_
    rw [Category.assoc, reassoc_of% hw, hN, hB', comp_const]
    rfl
  have hsquare : imageCls F φ₀ ≫ constCls Q θb =
      constCls Q θ ≫ MapEdge.cls δf hδ₀ hδ₁ :=
    MapEdge.cls_square φsq _ _ _ _ _ _ _ _ _ _ _ _ hφsq₀ hsideB hsideA rfl
  -- the composite
  let Φ := pairsPush c hc (Over.mk α) ≫
    mapOver.precomp (pullback.lift ι₁ w hw) (pullback.lift_snd _ _ _) (proj q a' N)
  obtain ⟨I₁, hI₁, hI₁e⟩ := exists_pointIso (q := q) (a := a') (b := N) w X B' hX hB'
  let ψ : Q ⟶ SSet.mapSpace (fibre q s' : SSet.{u}) X B' := Φ ≫ I₁
  let κ : Q ⟶ pullback (proj q a b) z :=
    pullback.lift (at₁ ≫ m) (stdSimplex.isTerminalObj₀.from _ ≫ w) (by
      simp only [at₁, m, Category.assoc, mapOver.ev_comp]
      exact (lift_fst_assoc _ _ _).trans ((Category.assoc _ _ _).trans (congrArg _ hw)))
  have hψ : MapSpace.family ψ ≫ (fibre q s').ι = (β_ _ _).hom ≫ arrow (κ ≫ c) := by
    simp only [ψ]
    rw [MapSpace.family_comp, Category.assoc, hI₁e,
      BraidedCategory.braiding_naturality_left_assoc, ← arrow_comp]
    refine congrArg (fun x => (β_ _ _).hom ≫ arrow x) ?_
    rw [show Φ ≫ pointEval q a' N w = lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫
        (Δ[0] ◁ Φ) ≫ mapOver.ev w (proj q a' N) from by
      rw [comp_lift_assoc, lift_whiskerLeft_assoc, Category.id_comp, Category.comp_id]
      congr 1]
    rw [pairsPush_precomp_ev, ← Category.assoc]
    refine congrArg (· ≫ c) (pullback.hom_ext ?_ ?_)
    · simp only [κ, at₁, Category.assoc, pullback.lift_fst, m]
      exact lift_whiskerRight_assoc _ _ _ _
    · simp only [κ, Category.assoc, pullback.lift_snd]
      exact lift_fst_assoc _ _ _
  have hprism : constCls Q η ≫ MapEdge.cls δf hδ₀ hδ₁ = MapSpace.cls ψ := by
    let σ : Q ⊗ Δ[2] ⟶ (fibre q s' : SSet.{u}) := Subcomplex.lift (κ ▷ Δ[2] ≫ P)
      (range_le_fibre q s' _ (by
        rw [Category.assoc, hPq, whiskerRight_fst_assoc]
        simp only [κ]
        rw [pullback.lift_snd_assoc, Category.assoc, ← Category.assoc z, ← Category.assoc w, hD,
          const_comp, comp_const, comp_const, hDs]))
    refine (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2 ⟨σ, ?_, ?_, ?_⟩
    all_goals rw [← cancel_mono (fibre q s').ι, Category.assoc, Subcomplex.lift_ι,
      whisker_exchange_assoc]
    · rw [hP₂, constEdge, Category.assoc, hedge η _ hη, ← comp_whiskerRight_assoc]
      simp only [κ, pullback.lift_snd]
      rw [comp_whiskerRight_assoc, ← Category.assoc (snd Q Δ[1]), ← Category.assoc]
      refine congrArg (fun x => x ≫ w ▷ Δ[1] ≫ ε) ?_
      exact CartesianMonoidalCategory.hom_ext _ _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
        (by simp)
    · rw [hP₀, hδf, BraidedCategory.braiding_naturality_left_assoc, ← arrow_comp]
      simp only [κ, pullback.lift_fst]
    · rw [hP₁, hψ, BraidedCategory.braiding_naturality_left_assoc, ← arrow_comp]
  -- conclusion
  obtain ⟨φ, hφ, hφe⟩ := he B
  obtain ⟨p, hp, hpc⟩ := MapSpace.exists_postcomp_isWeakEquivalence X hθb
  have hcomp : edgeCls e Q ≫ imageCls F φ₀ = MapSpace.cls (φ₀ ≫ φ) := by
    obtain ⟨σ, h₂, h₀, h₁⟩ := hφ
    refine (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2 ⟨(φ₀ ▷ _) ≫ σ, ?_, ?_, ?_⟩
    · rw [whisker_exchange_assoc, h₂, CartesianMonoidalCategory.whiskerRight_snd_assoc]
    · rw [whisker_exchange_assoc, h₀]
      simp only [MapSpace.family, Category.assoc]
    · rw [whisker_exchange_assoc, h₁]
      simp only [MapSpace.family, comp_whiskerRight, Category.assoc]
  have key : MapSpace.cls ((φ₀ ≫ φ) ≫ p) = MapSpace.cls ψ := by
    rw [hpc, ← hcomp, Category.assoc, hsquare, ← hprism, ← Category.assoc]
    exact congrArg (· ≫ MapEdge.cls δf hδ₀ hδ₁) (constCls_comp t)
  have hφw : HigherCat.IsWeakEquivalence φ := by
    obtain ⟨g, hg, hg'⟩ := (MapSpace.isHomotopyEquivalence_iff φ).1 hφe
    exact HigherCat.isWeakEquivalence_of_homotopyInverse φ g (MapSpace.homotopyClass_mk_eq hg)
      (MapSpace.homotopyClass_mk_eq hg')
  have hY : HigherCat.IsWeakEquivalence Y := by
    refine (leftFibrations_proj hq hab ha hb).isWeakEquivalence_precomp _
      leftAnodyne_ι₀_point _
  have hψw : HigherCat.IsWeakEquivalence ψ :=
    HigherCat.IsWeakEquivalence.of_homotopyClass_eq
      (f := (φ₀ ≫ φ) ≫ p) (((hY.comp (HigherCat.isWeakEquivalence_of_isIso I₀)).comp hφw).comp hp)
      (MapSpace.homotopyClass_mk_eq key)
  exact (HigherCat.isWeakEquivalence_of_isIso I₁).of_comp_right hψw

end InfinityCat
