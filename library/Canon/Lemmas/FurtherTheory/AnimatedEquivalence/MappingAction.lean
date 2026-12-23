import Canon.Lemmas.InfinityCat.CoCartesianMarkedExtension
import Canon.Lemmas.InfinityCat.Monadicity.UniversalArrowTransport
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence
import Canon.Lemmas.InfinityCat.UniversalArrowInitial
import Canon.Lemmas.SSet.ComponentSubcomplex

/-!
# The action of a map on mapping spaces

A map `p : X ⟶ Y` of simplicial sets acts on mapping spaces.  If it is an inner fibration of
quasicategories, the action lifts simplices of the mapping spaces of `Y` from their first vertex,
because a simplex of a mapping space can be pulled to its first vertex along invertible edges.  If
it is a trivial fibration, the action is a weak equivalence.

## Main definitions and results

* `FurtherTheory.AnimatedEquivalence.push`: the action.
* `FurtherTheory.AnimatedEquivalence.exists_lift_push`: lifting from the first vertex.
* `FurtherTheory.AnimatedEquivalence.isWeakEquivalence_push`: the action of a trivial fibration.
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  SSet InfinityCat

noncomputable section

namespace FurtherTheory.AnimatedEquivalence

variable {X Y : SSet.{w}} (p : X ⟶ Y) {a b : X _⦋0⦌} {a' b' : Y _⦋0⦌}
  (ha : p.app _ a = a') (hb : p.app _ b = b')

include ha hb in
/-- The tautological family of a mapping space can be mapped. -/
theorem exists_push : ∃ q : SSet.mapSpace X a b ⟶ SSet.mapSpace Y a' b',
    MapSpace.family q = MapSpace.family (𝟙 _) ≫ p :=
  MapSpace.exists_family_eq _
    (by rw [MapSpace.ι₀_family_assoc, const_comp, ha])
    (by rw [MapSpace.ι₁_family_assoc, const_comp, hb])

/-- The action of a map on mapping spaces, the images of the ends being given. -/
def push : SSet.mapSpace X a b ⟶ SSet.mapSpace Y a' b' :=
  (exists_push p ha hb).choose

/-- The action of a map on families. -/
theorem family_push {M : SSet.{w}} (φ : M ⟶ SSet.mapSpace X a b) :
    MapSpace.family (φ ≫ push p ha hb) = MapSpace.family φ ≫ p := by
  rw [MapSpace.family_comp, push, (exists_push p ha hb).choose_spec, ← Category.assoc,
    ← MapSpace.family_comp, Category.comp_id]

/-- The action of a map on the tautological family. -/
theorem family_push_id : MapSpace.family (push p ha hb) = MapSpace.family (𝟙 _) ≫ p :=
  (exists_push p ha hb).choose_spec

/-- The action of a trivial fibration of quasicategories is a weak equivalence. -/
theorem isWeakEquivalence_push [Quasicategory X] [Quasicategory Y]
    (hp : (MorphismProperty.monomorphisms SSet.{w}).rlp p) :
    HigherCat.IsWeakEquivalence (push p ha hb) := by
  subst ha hb
  have h : push p rfl rfl = mapSpaceMap p a b := MapSpace.hom_ext_family (by
    rw [← Category.id_comp (push p rfl rfl), family_push, MapSpace.family_id]
    exact (whiskerRight_mapSpaceMap_comp_eval p a b).symm)
  rw [h]
  exact IsHomotopyEquivalence.isWeakEquivalence
    (isFullyFaithful_iff.1 (isEquivalence_of_trivialFibration p fun n =>
    hp _ (MorphismProperty.monomorphisms.infer_property _)).isFullyFaithful_mapSpace a b)

/-- The part of `Δ[m] ⊗ Δ[1]` over the vertex `0` and over the ends of `Δ[1]`. -/
def openBox (m : ℕ) : (Δ[m] ⊗ Δ[1] : SSet.{w}).Subcomplex where
  obj _ := {z | (∀ k, SSet.stdSimplex.asOrderHom z.1 k = 0) ∨
    ∃ i : Fin 2, ∀ k, SSet.stdSimplex.asOrderHom z.2 k = i}
  map θ _ := by
    rintro (h | ⟨i, h⟩)
    · exact Or.inl fun k => h _
    · exact Or.inr ⟨i, fun k => h _⟩

/-- **The action of an inner fibration on mapping spaces lifts simplices from their first
vertex.** -/
theorem exists_lift_push [Quasicategory Y] (hp : InnerFibration p) (m : ℕ)
    (t : Δ[0] ⟶ SSet.mapSpace X a b) (s : Δ[m] ⟶ SSet.mapSpace Y a' b')
    (h : SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) ≫ s = t ≫ push p ha hb) :
    ∃ l : Δ[m] ⟶ SSet.mapSpace X a b,
      SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) ≫ l = t ∧ l ≫ push p ha hb = s := by
  let w : Δ[m] ⊗ Δ[1] ⟶ X := MapSpace.family (SSet.stdSimplex.isTerminalObj₀.from Δ[m] ≫ t)
  let v : Δ[1] ⊗ (Δ[m] ⊗ Δ[1]) ⟶ Y :=
    lift (lift (fst _ _) (snd _ _ ≫ fst _ _) ≫ pullToZero m) (snd _ _ ≫ snd _ _) ≫
      MapSpace.family s
  have hwt : ∀ (d : SimplexCategoryᵒᵖ) (x : (Δ[m] : SSet.{w}).obj d)
      (i : (Δ[1] : SSet.{w}).obj d) (q : (Δ[0] : SSet.{w}).obj d),
      w.app d (x, i) = (MapSpace.family t).app d (q, i) := fun d x i q => by
    change (MapSpace.family (SSet.stdSimplex.isTerminalObj₀.from Δ[m] ≫ t)).app d (x, i) = _
    rw [MapSpace.family_comp]
    exact congrArg (fun q => (MapSpace.family t).app d (q, i))
      (SSet.stdSimplex.ext _ _ fun k => Subsingleton.elim (α := Fin 1) _ _)
  have hzero : ∀ (d : SimplexCategoryᵒᵖ) (x : (Δ[m] : SSet.{w}).obj d)
      (i : (Δ[1] : SSet.{w}).obj d), (∀ k, SSet.stdSimplex.asOrderHom x k = 0) →
      (MapSpace.family s).app d (x, i) = p.app d (w.app d (x, i)) := fun d x i hx => by
    have e := congrArg (fun φ => (MapSpace.family φ).app d
      ((SSet.stdSimplex.isTerminalObj₀.from Δ[m]).app d x, i)) h
    rw [MapSpace.family_comp, family_push] at e
    refine Eq.trans (congrArg (fun y => (MapSpace.family s).app d (y, i)) ?_) e
    exact SSet.stdSimplex.ext _ _ fun k => (hx k).trans rfl
  have hend : ∀ (ε : Fin 2) (d : SimplexCategoryᵒᵖ) (x y : (Δ[m] : SSet.{w}).obj d)
      (i : (Δ[1] : SSet.{w}).obj d), (∀ k, SSet.stdSimplex.asOrderHom i k = ε) →
      (MapSpace.family s).app d (y, i) = p.app d (w.app d (x, i)) := fun ε d x y i hi => by
    fin_cases ε
    · obtain rfl : i = SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0) :=
        SSet.stdSimplex.ext _ _ hi
      have e₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (MapSpace.ι₀_family s) d) y
      have e₂ := ConcreteCategory.congr_hom (NatTrans.congr_app
        (congrArg (· ≫ p) (MapSpace.ι₀_family (SSet.stdSimplex.isTerminalObj₀.from Δ[m] ≫ t))) d) x
      rw [const_comp, ha] at e₂
      exact e₁.trans e₂.symm
    · obtain rfl : i = SSet.stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 1) :=
        SSet.stdSimplex.ext _ _ hi
      have e₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (MapSpace.ι₁_family s) d) y
      have e₂ := ConcreteCategory.congr_hom (NatTrans.congr_app
        (congrArg (· ≫ p) (MapSpace.ι₁_family (SSet.stdSimplex.isTerminalObj₀.from Δ[m] ≫ t))) d) x
      rw [const_comp, hb] at e₂
      exact e₁.trans e₂.symm
  obtain ⟨l, hl, -, hlp⟩ := exists_lift_homotopy_zero (p := p) (openBox m)
    (fun b => Or.inr ⟨SSet.stdSimplex.asOrderHom b.2 0, fun k => by
      rw [Subsingleton.elim (α := Fin 1) k 0]⟩)
    (snd _ _ ≫ (openBox m).ι ≫ w) w v (by simp) (by
      ext d ⟨r, ⟨⟨x, i⟩, hx⟩⟩
      refine Eq.symm ?_
      rcases hx with hx | ⟨ε, hε⟩
      · refine hzero d _ i fun k => ?_
        refine (asOrderHom_pullToZero m (r, x) k).trans ?_
        split_ifs
        · rfl
        · exact hx k
      · exact hend ε d x _ i hε) (by
      ext d ⟨x, i⟩
      exact (hzero d _ i fun k => (asOrderHom_pullToZero m _ k).trans (if_pos rfl)).symm)
    (fun n b _ _ => by
      rw [SSet.yonedaEquiv_comp]
      refine (congrArg (fun e => IsCoCartesianEdge p ((snd (Δ[1] : SSet.{w}) _ ≫
        (openBox m).ι ≫ w).app (op ⦋1⦌) e)) (yonedaEquiv_lift_id_const _)).mpr ?_
      exact isCoCartesianEdge_app_σ hp ((openBox m).ι ≫ w) _)
  have hbox : ∀ (d : SimplexCategoryᵒᵖ) (x : (Δ[m] : SSet.{w}).obj d)
      (i : (Δ[1] : SSet.{w}).obj d) (_ : (x, i) ∈ (openBox m).obj d)
      (r : (Δ[1] : SSet.{w}).obj d), l.app d (r, (x, i)) = w.app d (x, i) := fun d x i hx r =>
    let y : (openBox m : SSet.{w}).obj d := ⟨(x, i), hx⟩
    congrArg (fun φ : Δ[1] ⊗ (openBox m : SSet.{w}) ⟶ X => φ.app d (r, y)) hl
  obtain ⟨τ, hτ⟩ := MapSpace.exists_family_eq (a := a) (b := b)
    (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ l) (by
      rw [← MapSpace.ι₀_family (SSet.stdSimplex.isTerminalObj₀.from Δ[m] ≫ t)]
      ext d x
      exact hbox d x _ (Or.inr ⟨0, fun _ => rfl⟩) _) (by
      rw [← MapSpace.ι₁_family (SSet.stdSimplex.isTerminalObj₀.from Δ[m] ≫ t)]
      ext d x
      exact hbox d x _ (Or.inr ⟨1, fun _ => rfl⟩) _)
  refine ⟨τ, MapSpace.hom_ext_family ?_, MapSpace.hom_ext_family ?_⟩
  · rw [MapSpace.family_comp, hτ]
    ext d ⟨x, i⟩
    exact (hbox d _ i (Or.inl fun _ => rfl) _).trans (hwt d _ i x)
  · rw [family_push, hτ, Category.assoc, hlp]
    ext d ⟨x, i⟩
    refine congrArg (fun y => (MapSpace.family s).app d (y, i)) ?_
    exact SSet.stdSimplex.ext _ _ fun k => (asOrderHom_pullToZero m _ k).trans
      (if_neg (by change ¬((1 : Fin 2) = 0); decide))

end FurtherTheory.AnimatedEquivalence
