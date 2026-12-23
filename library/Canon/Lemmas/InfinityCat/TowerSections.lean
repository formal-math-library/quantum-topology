import Canon.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.DeformationAnodyne
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.PairsMap
import Mathlib.CategoryTheory.Category.ULift

/-!
# Sections of a left fibration over the tower index

The nerve of `ℕᵒᵖ` is the union of its stages, the simplices all of whose vertices are at most `m`;
each stage has an initial vertex. So maps over `T` from this nerve into a left fibration are the
limit of the maps from the stages, along restrictions that are Kan fibrations, and maps from the
stage `m` are evaluated at `m` by a weak equivalence.

## Main results

* `InfinityCat.TowerSections.tower`, `InfinityCat.TowerSections.isLimitCone`: the tower of maps
  from the stages and its limit.
* `InfinityCat.TowerSections.fibration_tower`: its maps are Kan fibrations.
* `InfinityCat.TowerSections.leftAnodyne_top`, `InfinityCat.TowerSections.isWeakEquivalence_evalTop`:
  the initial vertex of a stage and evaluation there.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits SSet
open HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace InfinityCat.TowerSections

/-- The index of towers, in the universe `u`. -/
abbrev index : SSet.{u} := nerve (AsSmall.{u, 0, 0} ℕᵒᵖ)

/-- The arrows of the index are unique. -/
theorem subsingleton_hom (a b : AsSmall.{u, 0, 0} ℕᵒᵖ) : Subsingleton (a ⟶ b) :=
  ⟨fun _ _ => ULift.ext _ _ (Subsingleton.elim _ _)⟩

/-- The number of an object of the index. -/
def number (a : AsSmall.{u, 0, 0} ℕᵒᵖ) : ℕ := (AsSmall.down.obj a).unop

/-- Arrows lower the number. -/
theorem number_le {a b : AsSmall.{u, 0, 0} ℕᵒᵖ} (f : a ⟶ b) : number b ≤ number a :=
  leOfHom (AsSmall.down.map f).unop

/-- The number of the first vertex of a simplex of the index, the greatest of all its vertices. -/
def degree {d : SimplexCategoryᵒᵖ} (x : index.{u}.obj d) : ℕ :=
  number ((x : ComposableArrows (AsSmall.{u, 0, 0} ℕᵒᵖ) d.unop.len).obj 0)

/-- Faces and degeneracies do not raise the degree. -/
theorem degree_map_le {d d' : SimplexCategoryᵒᵖ} (f : d ⟶ d') (x : index.{u}.obj d) :
    degree (index.map f x) ≤ degree x :=
  number_le ((x : ComposableArrows _ d.unop.len).map (homOfLE (Fin.zero_le (f.unop.toOrderHom 0))))

/-- The stage `m` of the index: the simplices with all vertices at most `m`. -/
def stage (m : ℕ) : index.{u}.Subcomplex :=
  fullSubcomplex index {v | degree v ≤ m}

/-- A simplex lies in the stage `m` exactly when its degree is at most `m`. -/
theorem mem_stage_iff {d : SimplexCategoryᵒᵖ} (x : index.{u}.obj d) (m : ℕ) :
    x ∈ (stage m).obj d ↔ degree x ≤ m :=
  ⟨fun h => h (SimplexCategory.const ⦋0⦌ d.unop 0), fun h v => (degree_map_le v.op x).trans h⟩

/-- The stages increase. -/
theorem stage_mono {m n : ℕ} (h : m ≤ n) : stage.{u} m ≤ stage n :=
  fun _ _ hx v => (hx v).trans h

variable {X T : SSet.{u}} (h : index ⟶ T) (q : X ⟶ T)

/-- The maps over the base from the stage `m`. -/
abbrev stageSections (m : ℕ) : SSet.{u} := mapOver ((stage m).ι ≫ h) q

/-- Restriction of the maps from a stage to an earlier one. -/
abbrev restrict {m n : ℕ} (hmn : m ≤ n) : stageSections h q n ⟶ stageSections h q m :=
  mapOver.precomp (Subcomplex.homOfLE (stage_mono hmn)) (by rfl) q

/-- The tower of the maps over the base from the stages. -/
def tower : ℕᵒᵖ ⥤ SSet.{u} where
  obj m := stageSections h q m.unop
  map f := restrict h q (leOfHom f.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Maps from the whole index restrict to the tower. -/
def cone : Cone (tower h q) where
  pt := mapOver h q
  π :=
    { app := fun m => mapOver.precomp (stage m.unop).ι rfl q
      naturality := fun _ _ _ => rfl }

variable {h q}

/-- The values of a compatible family on a simplex of degree at most `m` do not depend on `m`. -/
theorem value_eq (s : Cone (tower h q)) {l d : SimplexCategoryᵒᵖ} (z : s.pt.obj l)
    (x : index.obj d) (α : (stdSimplex.obj l.unop).obj d) {m : ℕ} (hm : degree x ≤ m) :
    ((s.π.app (op m)).app l z).1.app d (⟨x, (mem_stage_iff x m).2 hm⟩, α) =
      ((s.π.app (op (degree x))).app l z).1.app d (⟨x, (mem_stage_iff x _).2 le_rfl⟩, α) :=
  congrArg (fun φ => (φ.app l z).1.app d
    ((⟨x, (mem_stage_iff x _).2 le_rfl⟩, α) :
      ((stage (degree x) : SSet.{u}) ⊗ stdSimplex.obj l.unop).obj d)) (s.w (homOfLE hm).op)

variable (h q)

/-- Maps over the base from the whole index are the limit of the maps from the stages. -/
def isLimitCone : IsLimit (cone h q) where
  lift s :=
    { app := fun l => ↾fun z =>
        ⟨{ app := fun d => ↾fun (p : (index ⊗ stdSimplex.obj l.unop : SSet.{u}).obj d) =>
            ((s.π.app (op (degree p.1))).app l z).1.app d
              (⟨p.1, (mem_stage_iff p.1 _).2 le_rfl⟩, p.2)
           naturality := fun d d' f => by
            refine ConcreteCategory.hom_ext _ _ fun p => ?_
            refine (value_eq s z (index.map f p.1) ((stdSimplex.obj l.unop).map f p.2)
              (degree_map_le f p.1)).symm.trans ?_
            exact NatTrans.naturality_apply ((s.π.app (op (degree p.1))).app l z).1 f
              ((⟨p.1, (mem_stage_iff p.1 _).2 le_rfl⟩, p.2) :
                ((stage (degree p.1) : SSet.{u}) ⊗ stdSimplex.obj l.unop).obj d) },
          NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun p => by
            have e : ((s.π.app (op (degree p.1))).app l z).1 ≫ q =
                fst _ _ ≫ (stage (degree p.1)).ι ≫ h := ((s.π.app (op (degree p.1))).app l z).2
            exact congrArg (fun g => g.app d ((⟨p.1, (mem_stage_iff p.1 _).2 le_rfl⟩, p.2) :
              ((stage (degree p.1) : SSet.{u}) ⊗ stdSimplex.obj l.unop).obj d)) e)⟩
      naturality := fun l l' g => ConcreteCategory.hom_ext _ _ fun z => Subtype.ext
        (NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun p => by
          exact congrArg (fun w => w.1.app d ((⟨p.1, (mem_stage_iff p.1 _).2 le_rfl⟩, p.2) :
            ((stage (degree p.1) : SSet.{u}) ⊗ stdSimplex.obj l'.unop).obj d))
            (NatTrans.naturality_apply (s.π.app (op (degree p.1))) g z))) }
  fac s := fun ⟨m⟩ => SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun z => Subtype.ext
    (NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun p => by
      exact (value_eq s z p.1.1 p.2 ((mem_stage_iff p.1.1 m).1 p.1.2)).symm))
  uniq s f hf := SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun z => Subtype.ext
    (NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun p => by
      have e := congrArg Subtype.val
        (ConcreteCategory.congr_hom (NatTrans.congr_app (hf (op (degree p.1))) l) z)
      exact congrArg (fun w => w.app d ((⟨p.1, (mem_stage_iff p.1 _).2 le_rfl⟩, p.2) :
        ((stage (degree p.1) : SSet.{u}) ⊗ stdSimplex.obj l.unop).obj d)) e))

variable {h q}

/-- The maps from a stage into a left fibration form a Kan complex. -/
theorem kanComplex_tower (hq : leftFibrations q) (m : ℕᵒᵖ) : KanComplex ((tower h q).obj m) :=
  hq.kanComplex_mapOver _

/-- The restrictions of the tower are Kan fibrations. -/
theorem fibration_tower (hq : leftFibrations q) (m : ℕ) :
    Fibration ((tower h q).map (homOfLE (Nat.le_succ m)).op) :=
  hq.fibration_precomp (g := (stage m).ι ≫ h) (h := (stage (m + 1)).ι ≫ h)
    (Subcomplex.homOfLE (stage_mono (Nat.le_succ m))) rfl

/-- The vertex `m` of the stage `m`. -/
def top (m : ℕ) : (stage.{u} m : SSet.{u}) _⦋0⦌ :=
  ⟨ComposableArrows.mk₀ (AsSmall.up.obj (op m)), (mem_stage_iff _ m).2 le_rfl⟩

/-- The inclusion of the vertex `m` is a monomorphism. -/
theorem mono_top (m : ℕ) : Mono (SSet.yonedaEquiv.symm (top.{u} m)) := by
  have : ∀ d, Mono ((SSet.yonedaEquiv.symm (top.{u} m)).app d) := fun d => (mono_iff_injective _).2
    fun a b _ => stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)
  exact NatTrans.mono_of_mono_app _

/-- The vertex `m` is initial in the stage `m`, and its inclusion is left anodyne. -/
theorem leftAnodyne_top (m : ℕ) : leftAnodyne (SSet.yonedaEquiv.symm (top.{u} m)) := by
  classical
  have hthin : Quiver.IsThin (AsSmall.{u, 0, 0} ℕᵒᵖ) := subsingleton_hom
  let obj : ∀ {d : SimplexCategoryᵒᵖ}, ((stage.{u} m : SSet.{u}) ⊗ Δ[1]).obj d →
      Fin (d.unop.len + 1) → AsSmall.{u, 0, 0} ℕᵒᵖ := fun p i =>
    if stdSimplex.asOrderHom p.2 i = 0 then AsSmall.up.obj (op m)
    else (p.1.1 : ComposableArrows _ _).obj i
  have hle : ∀ {d : SimplexCategoryᵒᵖ} (p : ((stage.{u} m : SSet.{u}) ⊗ Δ[1]).obj d) (i),
      number (obj p i) ≤ m := fun p i => by
    simp only [obj]
    split_ifs
    · exact le_rfl
    · exact (number_le ((p.1.1 : ComposableArrows _ _).map (homOfLE (Fin.zero_le i)))).trans
        ((mem_stage_iff _ m).1 p.1.2)
  have hanti : ∀ {d : SimplexCategoryᵒᵖ} (p : ((stage.{u} m : SSet.{u}) ⊗ Δ[1]).obj d) {i j},
      i ≤ j → number (obj p j) ≤ number (obj p i) := fun p i j hij => by
    by_cases hi : stdSimplex.asOrderHom p.2 i = 0
    · exact (hle p j).trans (le_of_eq (by simp only [obj, if_pos hi]; rfl))
    · have hj : ¬ stdSimplex.asOrderHom p.2 j = 0 := fun e =>
        hi (le_antisymm (((stdSimplex.asOrderHom p.2).monotone hij).trans e.le) (Fin.zero_le _))
      simp only [obj, if_neg hi, if_neg hj]
      exact number_le ((p.1.1 : ComposableArrows _ _).map (homOfLE hij))
  let value : ∀ {d : SimplexCategoryᵒᵖ} (p : ((stage.{u} m : SSet.{u}) ⊗ Δ[1]).obj d),
      ComposableArrows (AsSmall.{u, 0, 0} ℕᵒᵖ) d.unop.len := fun p =>
    { obj := obj p
      map := fun f => AsSmall.up.map (homOfLE (hanti p (leOfHom f))).op
      map_id := fun _ => (hthin _ _).elim _ _
      map_comp := fun _ _ => (hthin _ _).elim _ _ }
  let H : (stage.{u} m : SSet.{u}) ⊗ Δ[1] ⟶ stage m :=
    { app := fun d => ↾fun p => ⟨value p, (mem_stage_iff _ m).2 (hle p 0)⟩
      naturality := fun d d' f => ConcreteCategory.hom_ext _ _ fun p => Subtype.ext
        (nerve.ext_of_isThin (funext fun i => rfl)) }
  have := mono_top.{u} m
  refine leftAnodyne_of_deformation _ (stdSimplex.isTerminalObj₀.from _) H (fst _ _) ?_ ?_ ?_
  · exact SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext
      (nerve.ext_of_isThin (funext fun i => by
        change (if stdSimplex.asOrderHom (((SSet.const (stdSimplex.obj₀Equiv.symm 0) :
            (stage.{u} m : SSet.{u}) ⟶ Δ[1]).app d) x) i = 0 then AsSmall.up.obj (op m)
          else (x.1 : ComposableArrows _ _).obj i) = AsSmall.up.obj (op m)
        exact if_pos rfl))
  · exact SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext
      (nerve.ext_of_isThin (funext fun i => by
        change (if stdSimplex.asOrderHom (((SSet.const (stdSimplex.obj₀Equiv.symm 1) :
            (stage.{u} m : SSet.{u}) ⟶ Δ[1]).app d) x) i = 0 then AsSmall.up.obj (op m)
          else (x.1 : ComposableArrows _ _).obj i) = (x.1 : ComposableArrows _ _).obj i
        exact if_neg (show ¬((1 : Fin 2) = 0) by decide)))
  · refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun p => Subtype.ext
      (nerve.ext_of_isThin (funext fun i => ?_))
    change AsSmall.up.obj (op m) = ite _ _ (AsSmall.up.obj (op m))
    exact (ite_self _).symm

/-- Evaluation of maps from the stage `m` at its initial vertex is a weak equivalence. -/
theorem isWeakEquivalence_evalTop (hq : leftFibrations q) (m : ℕ) :
    HigherCat.IsWeakEquivalence
      (mapOver.precomp (SSet.yonedaEquiv.symm (top m)) rfl q : stageSections h q m ⟶ _) :=
  have := mono_top.{u} m
  hq.isWeakEquivalence_precomp _ (leftAnodyne_top m) rfl

end InfinityCat.TowerSections

end
