import Canon.Lemmas.InfinityCat.RelativeLocalization.CylinderMap
import Canon.Lemmas.InfinityCat.RelativeLocalization.Total
import Canon.Lemmas.TangleGeneral.Fibration.Cofree

/-!
# The step to the last vertex

For a chain `b : Δ[n] ⟶ N(I)` with last object `j`, the pullback of the relative nerve of `F`
is a retract of the cylinder of its part away from the last vertex, embedded in `F j ⊗ P` for a
cofree simplicial set `P`.  So a natural transformation whose components have the lifting
property of localizations gives such a map of pullbacks, once it does so away from the last
vertex (compare Hinich, *Dwyer–Kan localization revisited*, 2.1).

## Main results

* `InfinityCat.RelativeLocalization.liftsInverting_totalMap_of_low`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

namespace InfinityCat.RelativeLocalization

open Monadicity LocalizationExistence
open Export (relativeNerve)

variable {I : Type u} [SmallCategory I] {F G : I ⥤ SSet.{u}}


/-- The simplices of a standard simplex that avoid the last vertex. -/
def low (n : SimplexCategory) : (SSet.stdSimplex.{u}.obj n).Subcomplex where
  obj _ := {d | ∀ i, (SSet.stdSimplex.objEquiv d).toOrderHom i ≠ Fin.last n.len}
  map θ _ h i := h (θ.unop.toOrderHom i)

/-- The map to `Δ[1]` that sends only the last vertex to `1`. -/
noncomputable def topCut (n : SimplexCategory) : SSet.stdSimplex.obj n ⟶ (Δ[1] : SSet.{u}) :=
  SSet.stdSimplex.map (SimplexCategory.Hom.mk ⟨fun i => if i = Fin.last n.len then (1 : Fin 2) else 0,
    fun i i' h => by
      dsimp only
      split_ifs with h₁ h₂
      exacts [le_rfl, absurd (le_antisymm (Fin.le_last i') (h₁.ge.trans h)) h₂, Fin.zero_le _, le_rfl]⟩)

theorem topCut_eq_zero {n m : SimplexCategory} (d : (SSet.stdSimplex.{u}.obj n).obj (op m))
    (i : Fin (m.len + 1)) :
    SSet.stdSimplex.asOrderHom ((topCut n).app (op m) d) i = 0 ↔
      (SSet.stdSimplex.objEquiv d).toOrderHom i ≠ Fin.last n.len := by
  change (if (SSet.stdSimplex.objEquiv d).toOrderHom i = Fin.last n.len then (1 : Fin 2) else 0) = 0 ↔ _
  split_ifs with h <;> simp [h]

variable {n : SimplexCategory} (b : SSet.stdSimplex.obj n ⟶ nerve I)

/-- The part of a pullback away from the last vertex. -/
noncomputable abbrev lowTotal (F : I ⥤ SSet.{u}) : (total b F : SSet.{u}).Subcomplex :=
  (low n).preimage (totalBase b F)

/-- A simplex whose last vertex is not the last one avoids the last vertex. -/
theorem eq_last_of_notMem_low {k : SimplexCategory} {d : (SSet.stdSimplex.{u}.obj n).obj (op k)}
    (h : d ∉ (low n).obj (op k)) :
    (SSet.stdSimplex.objEquiv d).toOrderHom (Fin.last k.len) = Fin.last n.len := by
  obtain ⟨i, hi⟩ := not_forall.1 h
  exact le_antisymm (Fin.le_last _)
    ((not_not.1 hi).ge.trans ((SSet.stdSimplex.objEquiv d).toOrderHom.monotone (Fin.le_last i)))

/-- Maps to a standard simplex are equal when they agree on vertices. -/
theorem hom_ext_vertices {A : SSet.{u}} {f g : A ⟶ SSet.stdSimplex.obj n}
    (h : ∀ v : A _⦋0⦌, (SSet.stdSimplex.objEquiv (f.app _ v)).toOrderHom 0 =
      (SSet.stdSimplex.objEquiv (g.app _ v)).toOrderHom 0) : f = g := by
  ext ⟨k⟩ a
  refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
    (funext fun i => ?_)))
  have e := h (A.map (SimplexCategory.const ⦋0⦌ k i).op a)
  rw [NatTrans.naturality_apply, NatTrans.naturality_apply] at e
  exact e

/-- Pushing to the last value respects equalities. -/
theorem pushLast_congr {A : SSet.{u}} {g g' : A ⟶ SSet.stdSimplex.obj n} {σ σ' : A ⟶ relativeNerve F}
    (hg : g = g') (hσ : σ = σ') (h : σ ≫ Export.relativeNerve.proj F = g ≫ b)
    (h' : σ' ≫ Export.relativeNerve.proj F = g' ≫ b) : pushLast b g σ h = pushLast b g' σ' h' := by
  subst hg hσ
  rfl

/-- Maps into a pullback over the same map are equal when they agree on `B` and after pushing to
the last value, if the simplices outside `B` end over the last vertex. -/
theorem total_hom_ext_over_last {A : SSet.{u}} {f f' : A ⟶ (total b F : SSet.{u})}
    (h₁ : f ≫ totalBase b F = f' ≫ totalBase b F) {B : A.Subcomplex}
    (hB : ∀ (k : SimplexCategory) (a : A.obj (op k)), a ∉ B.obj (op k) →
      (SSet.stdSimplex.objEquiv ((f ≫ totalBase b F).app (op k) a)).toOrderHom (Fin.last k.len) =
        Fin.last n.len)
    (hBeq : B.ι ≫ f = B.ι ≫ f') (hpush : f ≫ totalPush b F = f' ≫ totalPush b F) : f = f' := by
  have hσ : (f ≫ totalValue b F) ≫ Export.relativeNerve.proj F = (f ≫ totalBase b F) ≫ b :=
    (Category.assoc _ _ _).trans ((congrArg (f ≫ ·) (totalValue_proj b F)).trans
      (Category.assoc _ _ _).symm)
  have hτ' : (f' ≫ totalValue b F) ≫ Export.relativeNerve.proj F = (f' ≫ totalBase b F) ≫ b :=
    (Category.assoc _ _ _).trans ((congrArg (f' ≫ ·) (totalValue_proj b F)).trans
      (Category.assoc _ _ _).symm)
  have hτ : (f' ≫ totalValue b F) ≫ Export.relativeNerve.proj F = (f ≫ totalBase b F) ≫ b :=
    hτ'.trans (congrArg (· ≫ b) h₁.symm)
  refine total_hom_ext h₁ (hom_ext_over_last b (f ≫ totalBase b F) hB hσ hτ
    (congrArg (· ≫ totalValue b F) hBeq) ?_)
  exact ((comp_pushLast b f _ _ (totalValue_proj b F) hσ).trans hpush).trans
    ((comp_pushLast b f' _ _ (totalValue_proj b F) hτ').symm.trans
      (pushLast_congr b h₁.symm rfl hτ' hτ))

/-- A change of last objects along an invertible morphism respects a stable class. -/
theorem mem_of_map_mem {W : ∀ i, (F.obj i) _⦋1⦌ → Prop}
    (hW : ∀ ⦃i j : I⦄ (f : i ⟶ j) (e), W i e → W j ((F.map f).app _ e)) {i j : I} (t : i ⟶ j)
    [IsIso t] {e : (F.obj i) _⦋1⦌} (h : W j ((F.map t).app _ e)) : W i e := by
  have h' := hW (inv t) _ h
  rw [map_map_apply, IsIso.hom_inv_id, F.map_id] at h'
  exact h'

/-- A map paired with another lands in a cylinder when its restrictions over `0` lie in the
subcomplex. -/
theorem range_lift_le_cylinder {A X : SSet.{u}} (f : A ⟶ X) (C : A.Subcomplex)
    (g : A ⟶ (Δ[1] : SSet.{u}))
    (hC : ∀ (l : SimplexCategory) (a : A.obj (op l)),
      (∀ i, SSet.stdSimplex.asOrderHom (g.app (op l) a) i = 0) → a ∈ C.obj (op l)) :
    Subcomplex.range (lift f g) ≤ cylinder (Subcomplex.range (C.ι ≫ f)) := by
  rintro m _ ⟨x, rfl⟩ ⟨l⟩ θ hθ
  refine ⟨⟨A.map θ x, hC l _ fun i => ?_⟩, NatTrans.naturality_apply f θ x⟩
  rw [NatTrans.naturality_apply]
  exact hθ i

/-- A commutative square carries the range of one side into the range of the other. -/
theorem range_le_preimage_range {A A' X X' : SSet.{u}} (g : A ⟶ A') (a : A ⟶ X) (a' : A' ⟶ X')
    (k : X ⟶ X') (w : g ≫ a' = a ≫ k) :
    Subcomplex.range a ≤ (Subcomplex.range a').preimage k := by
  rintro m _ ⟨c, rfl⟩
  exact ⟨g.app m c, ConcreteCategory.congr_hom (NatTrans.congr_app w m) c⟩

/-! ### The retraction of the cylinder -/

section Retraction

variable {P : SSet.{u}} (p : (total b F : SSet.{u}) ⟶ P)

/-- The push to the last value, paired with `p`. -/
noncomputable abbrev pushPair :
    (total b F : SSet.{u}) ⟶ F.obj (lastObj b (topSimplex n)) ⊗ P :=
  lift (totalPush b F) p

/-- The image of the part away from the last vertex. -/
noncomputable abbrev lowImage : (F.obj (lastObj b (topSimplex n)) ⊗ P : SSet.{u}).Subcomplex :=
  Subcomplex.range ((lowTotal b F).ι ≫ pushPair b p)

/-- The map into the cylinder. -/
noncomputable def toCylinder : (total b F : SSet.{u}) ⟶ (cylinder (lowImage b p) : SSet.{u}) :=
  Subcomplex.lift (lift (pushPair b p) (totalBase b F ≫ topCut n))
    (range_lift_le_cylinder (pushPair b p) (lowTotal b F) (totalBase b F ≫ topCut n)
      fun _ _ h i => (topCut_eq_zero _ i).1 (h i))

/-- The part of the cylinder over `0`. -/
noncomputable def zeroPart : (cylinder (lowImage b p) : SSet.{u}).Subcomplex where
  obj _ := {x | ∀ i, SSet.stdSimplex.asOrderHom x.1.2 i = 0}
  map _ _ h _ := h _

/-- The part over `0` lies over the image. -/
noncomputable def zeroToImage : (zeroPart b p : SSet.{u}) ⟶ (lowImage b p : SSet.{u}) :=
  Subcomplex.lift ((zeroPart b p).ι ≫ (cylinder (lowImage b p)).ι ≫ fst _ _) (by
    rintro m _ ⟨x, rfl⟩
    have h := x.1.2 (𝟙 m) fun i => by
      rw [CategoryTheory.Functor.map_id_apply]
      exact x.2 i
    rwa [CategoryTheory.Functor.map_id_apply] at h)

/-- The part away from the last vertex lies over `0`. -/
noncomputable def lowToZero : (lowTotal b F : SSet.{u}) ⟶ (zeroPart b p : SSet.{u}) :=
  Subcomplex.lift ((lowTotal b F).ι ≫ toCylinder b p) (by
    rintro ⟨m⟩ _ ⟨c, rfl⟩ l
    exact (topCut_eq_zero _ l).2 (c.2 l))

theorem lowToZero_ι :
    lowToZero b p ≫ (zeroPart b p).ι = (lowTotal b F).ι ≫ toCylinder b p :=
  rfl

theorem toCylinder_fst :
    toCylinder b p ≫ (cylinder (lowImage b p)).ι ≫ fst _ _ = pushPair b p :=
  rfl

variable [Mono ((lowTotal b F).ι ≫ pushPair b p)]

instance : IsIso (Subcomplex.toRange ((lowTotal b F).ι ≫ pushPair b p)) :=
  have : Mono (Subcomplex.toRange ((lowTotal b F).ι ≫ pushPair b p)) :=
    mono_of_mono_fac (Subcomplex.toRange_ι _)
  isIso_of_mono_of_epi _

/-- The part over `0` is the part away from the last vertex. -/
noncomputable def zeroLow : (zeroPart b p : SSet.{u}) ⟶ (lowTotal b F : SSet.{u}) :=
  zeroToImage b p ≫ inv (Subcomplex.toRange ((lowTotal b F).ι ≫ pushPair b p))

@[reassoc]
theorem zeroLow_pushPair : zeroLow b p ≫ (lowTotal b F).ι ≫ pushPair b p =
    (zeroPart b p).ι ≫ (cylinder (lowImage b p)).ι ≫ fst _ _ := by
  rw [zeroLow, Category.assoc, (IsIso.inv_comp_eq _).2 (Subcomplex.toRange_ι _).symm]
  rfl

/-- The simplex away from the last vertex is determined by its image. -/
theorem zeroLow_eq {m : SimplexCategoryᵒᵖ} (x : (zeroPart b p : SSet.{u}).obj m)
    (c : (lowTotal b F : SSet.{u}).obj m)
    (h : ((lowTotal b F).ι ≫ pushPair b p).app m c = x.1.1.1) :
    (zeroLow b p).app m x = c := by
  refine injective_of_mono (((lowTotal b F).ι ≫ pushPair b p).app m) ?_
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app (zeroLow_pushPair b p) m) x
  exact (e.trans (show _ = x.1.1.1 from rfl)).trans h.symm

theorem lowToZero_zeroLow : lowToZero b p ≫ zeroLow b p = 𝟙 _ := by
  rw [← cancel_mono ((lowTotal b F).ι ≫ pushPair b p), Category.assoc, zeroLow_pushPair,
    ← Category.assoc, lowToZero_ι, Category.assoc, toCylinder_fst, Category.id_comp]

/-- The vertex of the standard simplex below a vertex of the cylinder. -/
noncomputable def vertexBelow (v : (cylinder (lowImage b p) : SSet.{u}) _⦋0⦌) :
    Fin (n.len + 1) :=
  open scoped Classical in
  if h : v ∈ (zeroPart b p).obj (op ⦋0⦌) then
    (SSet.stdSimplex.objEquiv ((totalBase b F).app _ ((zeroLow b p).app _ ⟨v, h⟩).1)).toOrderHom 0
  else Fin.last n.len

/-- The vertices below those of a simplex over `0` are those of the simplex below it. -/
theorem vertexBelow_map {k : SimplexCategory} (x : (zeroPart b p : SSet.{u}).obj (op k))
    (i : Fin (k.len + 1)) :
    vertexBelow b p ((cylinder (lowImage b p) : SSet.{u}).map
        (SimplexCategory.const ⦋0⦌ k i).op x.1) =
      (SSet.stdSimplex.objEquiv ((totalBase b F).app _ ((zeroLow b p).app _ x).1)).toOrderHom i := by
  let y : (zeroPart b p : SSet.{u}) _⦋0⦌ :=
    (zeroPart b p : SSet.{u}).map (SimplexCategory.const ⦋0⦌ k i).op x
  rw [vertexBelow, dif_pos]; swap
  · exact y.2
  change (SSet.stdSimplex.objEquiv ((totalBase b F).app _ ((zeroLow b p).app _ y).1)).toOrderHom 0 = _
  rw [show (zeroLow b p).app _ y = (lowTotal b F : SSet.{u}).map
    (SimplexCategory.const ⦋0⦌ k i).op ((zeroLow b p).app _ x) from
      NatTrans.naturality_apply (zeroLow b p) _ x]
  rfl

theorem vertexBelow_mono {k : SimplexCategory}
    (x : (cylinder (lowImage b p) : SSet.{u}).obj (op k)) {i i' : Fin (k.len + 1)} (h : i ≤ i') :
    vertexBelow b p ((cylinder (lowImage b p) : SSet.{u}).map
        (SimplexCategory.const ⦋0⦌ k i).op x) ≤
      vertexBelow b p ((cylinder (lowImage b p) : SSet.{u}).map
        (SimplexCategory.const ⦋0⦌ k i').op x) := by
  by_cases h' : (cylinder (lowImage b p) : SSet.{u}).map (SimplexCategory.const ⦋0⦌ k i').op x ∈
      (zeroPart b p).obj (op ⦋0⦌)
  · let θ : ⦋1⦌ ⟶ k := SimplexCategory.mkOfLe i i' h
    have hz : (cylinder (lowImage b p) : SSet.{u}).map θ.op x ∈ (zeroPart b p).obj (op ⦋1⦌) := by
      intro l
      fin_cases l
      · exact le_antisymm
          (((SSet.stdSimplex.asOrderHom x.1.2).monotone h).trans_eq (h' 0)) (Fin.zero_le _)
      · exact h' 0
    have e₀ := vertexBelow_map b p (k := ⦋1⦌) ⟨_, hz⟩ 0
    have e₁ := vertexBelow_map b p (k := ⦋1⦌) ⟨_, hz⟩ 1
    rw [← Functor.map_comp_apply, ← op_comp, SimplexCategory.const_comp] at e₀ e₁
    exact e₀.trans_le (((SSet.stdSimplex.objEquiv _).toOrderHom.monotone (Fin.zero_le _)).trans_eq
      e₁.symm)
  · exact (Fin.le_last _).trans_eq (by rw [vertexBelow, dif_neg h'])

/-- The map from the cylinder to the standard simplex. -/
noncomputable def cylinderProj : (cylinder (lowImage b p) : SSet.{u}) ⟶ SSet.stdSimplex.obj n where
  app m := ↾fun x => SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun i => vertexBelow b p ((cylinder (lowImage b p) : SSet.{u}).map
      (SimplexCategory.const ⦋0⦌ m.unop i).op x), fun _ _ h => vertexBelow_mono b p x h⟩)
  naturality m m' θ := ConcreteCategory.hom_ext _ _ fun x => by
    refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun i => ?_)))
    refine congrArg (vertexBelow b p) ?_
    change (cylinder (lowImage b p) : SSet.{u}).map _
      ((cylinder (lowImage b p) : SSet.{u}).map θ x) = _
    rw [← Functor.map_comp_apply]
    exact congrArg (fun φ => (cylinder (lowImage b p) : SSet.{u}).map φ x)
      (Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ rfl))

theorem cylinderProj_vertex (v : (cylinder (lowImage b p) : SSet.{u}) _⦋0⦌) :
    (SSet.stdSimplex.objEquiv ((cylinderProj b p).app _ v)).toOrderHom 0 = vertexBelow b p v := by
  change vertexBelow b p ((cylinder (lowImage b p) : SSet.{u}).map
    (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op v) = _
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ from Subsingleton.elim _ _, op_id,
    CategoryTheory.Functor.map_id_apply]

theorem zeroPart_cylinderProj : (zeroPart b p).ι ≫ cylinderProj b p =
    zeroLow b p ≫ (lowTotal b F).ι ≫ totalBase b F := by
  ext m x
  exact SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
    (funext fun i => vertexBelow_map b p x i)))

/-- The simplices of the cylinder outside the part over `0` end over the last vertex. -/
theorem cylinderProj_last (k : SimplexCategory)
    (x : (cylinder (lowImage b p) : SSet.{u}).obj (op k))
    (hx : x ∉ (zeroPart b p).obj (op k)) :
    (SSet.stdSimplex.objEquiv ((cylinderProj b p).app (op k) x)).toOrderHom (Fin.last k.len) =
      Fin.last n.len := by
  obtain ⟨i, hi⟩ := not_forall.1 hx
  change vertexBelow b p _ = _
  rw [vertexBelow, dif_neg]
  refine fun h => hi (le_antisymm ?_ (Fin.zero_le _))
  exact ((SSet.stdSimplex.asOrderHom x.1.2).monotone (Fin.le_last i)).trans_eq (h 0)

/-- The pullback is a retract of the cylinder. -/
theorem exists_retraction :
    ∃ Φ : (cylinder (lowImage b p) : SSet.{u}) ⟶ (total b F : SSet.{u}),
      Φ ≫ totalBase b F = cylinderProj b p ∧
        (zeroPart b p).ι ≫ Φ = zeroLow b p ≫ (lowTotal b F).ι ∧
          Φ ≫ totalPush b F = (cylinder (lowImage b p)).ι ≫ fst _ _ ≫ fst _ _ ∧
            toCylinder b p ≫ Φ = 𝟙 _ := by
  let e : (zeroPart b p : SSet.{u}) ⟶ (total b F : SSet.{u}) := zeroLow b p ≫ (lowTotal b F).ι
  have hσ : (e ≫ totalValue b F) ≫ Export.relativeNerve.proj F =
      (e ≫ totalBase b F) ≫ b :=
    (Category.assoc _ _ _).trans ((congrArg (e ≫ ·) (totalValue_proj b F)).trans
      (Category.assoc _ _ _).symm)
  have hg : (zeroPart b p).ι ≫ cylinderProj b p = e ≫ totalBase b F :=
    (zeroPart_cylinderProj b p).trans (Category.assoc _ _ _).symm
  obtain ⟨Λ, hΛ, hΛB, hΛl⟩ := exists_extension_over_last b (cylinderProj b p)
    (cylinderProj_last b p) (e ≫ totalValue b F) (hσ.trans (congrArg (· ≫ b) hg.symm))
    ((cylinder (lowImage b p)).ι ≫ fst _ _ ≫ fst _ _) (by
      refine Eq.trans ?_ (pushLast_congr b hg rfl _ hσ).symm
      refine Eq.trans ?_ (comp_pushLast b e _ _ (totalValue_proj b F) hσ).symm
      have h := congrArg (· ≫ fst _ _) (zeroLow_pushPair b p)
      simp only [Category.assoc, pushPair, lift_fst] at h
      simpa [e] using h.symm)
  let Φ : (cylinder (lowImage b p) : SSet.{u}) ⟶ (total b F : SSet.{u}) :=
    totalLift (cylinderProj b p) Λ hΛ
  have hΦ₁ : Φ ≫ totalBase b F = cylinderProj b p := rfl
  have hΦ₂ : (zeroPart b p).ι ≫ Φ = e := total_hom_ext hg hΛB
  have hΦσ : (Φ ≫ totalValue b F) ≫ Export.relativeNerve.proj F =
      (Φ ≫ totalBase b F) ≫ b :=
    (Category.assoc _ _ _).trans ((congrArg (Φ ≫ ·) (totalValue_proj b F)).trans
      (Category.assoc _ _ _).symm)
  have hΦ₃ : Φ ≫ totalPush b F = (cylinder (lowImage b p)).ι ≫ fst _ _ ≫ fst _ _ :=
    (comp_pushLast b Φ _ _ (totalValue_proj b F) hΦσ).symm.trans
      ((pushLast_congr b hΦ₁ (show Φ ≫ totalValue b F = Λ from rfl) hΦσ hΛ).trans hΛl)
  refine ⟨Φ, hΦ₁, hΦ₂, hΦ₃, ?_⟩
  have hbase : (toCylinder b p ≫ Φ) ≫ totalBase b F = 𝟙 _ ≫ totalBase b F := by
    rw [Category.assoc, hΦ₁, Category.id_comp]
    ext ⟨k⟩ x
    refine SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun i => ?_)))
    let x₀ := (total b F : SSet.{u}).map (SimplexCategory.const ⦋0⦌ k i).op x
    change vertexBelow b p ((cylinder (lowImage b p) : SSet.{u}).map
      (SimplexCategory.const ⦋0⦌ k i).op ((toCylinder b p).app (op k) x)) = _
    rw [← NatTrans.naturality_apply (toCylinder b p) (SimplexCategory.const ⦋0⦌ k i).op x]
    by_cases h : (toCylinder b p).app _ x₀ ∈ (zeroPart b p).obj (op ⦋0⦌)
    · rw [vertexBelow, dif_pos h]
      rw [zeroLow_eq b p ⟨_, h⟩ ⟨x₀, fun l => (topCut_eq_zero _ l).1 (h l)⟩ rfl]
      rfl
    · rw [vertexBelow, dif_neg h]
      by_contra hi
      refine h fun l => (topCut_eq_zero _ l).2 ?_
      rw [Subsingleton.elim (α := Fin 1) l 0]
      exact fun h' => hi h'.symm
  refine total_hom_ext_over_last b hbase (B := lowTotal b F) (fun k a ha => ?_) ?_ ?_
  · rw [hbase]
    exact eq_last_of_notMem_low (d := (totalBase b F).app (op k) a) ha
  · rw [Category.comp_id, ← Category.assoc, ← lowToZero_ι, Category.assoc, hΦ₂]
    simp only [e, ← Category.assoc, lowToZero_zeroLow, Category.id_comp]
  · rw [Category.assoc, hΦ₃, Category.id_comp]
    rfl

end Retraction

/-- The restriction of the map of pullbacks to the parts away from the last vertex. -/
noncomputable def lowMap (α : F ⟶ G) :
    (lowTotal b F : SSet.{u}) ⟶ (lowTotal b G : SSet.{u}) :=
  restrictMap (totalMap α b) (A' := lowTotal b G) fun _ _ h => h

theorem lowMap_ι (α : F ⟶ G) :
    lowMap b α ≫ (lowTotal b G).ι = (lowTotal b F).ι ≫ totalMap α b :=
  rfl

/-! ### Naturality of the retraction -/

section Naturality

variable (L : F ⟶ G) {P : SSet.{u}} (p' : (total b G : SSet.{u}) ⟶ P)

/-- The map of the embeddings' targets. -/
noncomputable abbrev pairMap :
    F.obj (lastObj b (topSimplex n)) ⊗ P ⟶ G.obj (lastObj b (topSimplex n)) ⊗ P :=
  L.app _ ▷ P

theorem totalMap_pushPair :
    totalMap L b ≫ pushPair b p' = pushPair b (totalMap L b ≫ p') ≫ pairMap b L := by
  rw [pushPair, comp_lift, totalMap_totalPush, pushPair, lift_whiskerRight]

theorem lowMap_pushPair : lowMap b L ≫ (lowTotal b G).ι ≫ pushPair b p' =
    ((lowTotal b F).ι ≫ pushPair b (totalMap L b ≫ p')) ≫ pairMap b L := by
  rw [← Category.assoc, lowMap_ι, Category.assoc, totalMap_pushPair, Category.assoc]

theorem lowImage_le :
    lowImage b (totalMap L b ≫ p') ≤ (lowImage b p').preimage (pairMap b L) :=
  range_le_preimage_range (lowMap b L) _ _ _ (lowMap_pushPair b L p')

/-- The map of cylinders of the last step. -/
noncomputable abbrev stepMap :
    (cylinder (lowImage b (totalMap L b ≫ p')) : SSet.{u}) ⟶
      (cylinder (lowImage b p') : SSet.{u}) :=
  cylinderMap (pairMap b L) (lowImage_le b L p')

theorem totalMap_toCylinder :
    totalMap L b ≫ toCylinder b p' = toCylinder b (totalMap L b ≫ p') ≫ stepMap b L p' := by
  rw [← cancel_mono (cylinder (lowImage b p')).ι, Category.assoc, Category.assoc]
  change totalMap L b ≫ lift (pushPair b p') (totalBase b G ≫ topCut n) =
    lift (pushPair b (totalMap L b ≫ p')) (totalBase b F ≫ topCut n) ≫ (pairMap b L ▷ Δ[1])
  rw [comp_lift, totalMap_pushPair, lift_whiskerRight]
  rfl

/-- The map of the parts over `0`. -/
noncomputable def zeroMap : (zeroPart b (totalMap L b ≫ p') : SSet.{u}) ⟶
    (zeroPart b p' : SSet.{u}) :=
  restrictMap (stepMap b L p') (A' := zeroPart b p') fun _ _ h => h

theorem zeroMap_ι :
    zeroMap b L p' ≫ (zeroPart b p').ι = (zeroPart b (totalMap L b ≫ p')).ι ≫ stepMap b L p' :=
  rfl

theorem stepMap_fst : stepMap b L p' ≫ (cylinder (lowImage b p')).ι ≫ fst _ _ =
    (cylinder (lowImage b (totalMap L b ≫ p'))).ι ≫ fst _ _ ≫ pairMap b L :=
  rfl

variable [Mono ((lowTotal b F).ι ≫ pushPair b (totalMap L b ≫ p'))]
  [Mono ((lowTotal b G).ι ≫ pushPair b p')]

theorem zeroMap_zeroLow :
    zeroMap b L p' ≫ zeroLow b p' = zeroLow b (totalMap L b ≫ p') ≫ lowMap b L := by
  rw [← cancel_mono ((lowTotal b G).ι ≫ pushPair b p'), Category.assoc, Category.assoc,
    lowMap_pushPair, zeroLow_pushPair, ← Category.assoc (zeroMap b L p'), zeroMap_ι,
    Category.assoc, stepMap_fst, ← Category.assoc (zeroLow b _), zeroLow_pushPair]
  simp only [Category.assoc]

theorem vertexBelow_stepMap (v : (cylinder (lowImage b (totalMap L b ≫ p')) : SSet.{u}) _⦋0⦌) :
    vertexBelow b p' ((stepMap b L p').app _ v) = vertexBelow b (totalMap L b ≫ p') v := by
  by_cases h : v ∈ (zeroPart b (totalMap L b ≫ p')).obj (op ⦋0⦌)
  · have h' : (stepMap b L p').app _ v ∈ (zeroPart b p').obj (op ⦋0⦌) := h
    have e : (zeroLow b p').app _ ⟨_, h'⟩ =
        (lowMap b L).app _ ((zeroLow b _).app _ ⟨v, h⟩) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (zeroMap_zeroLow b L p') _) ⟨v, h⟩
    rw [vertexBelow, dif_pos h', vertexBelow, dif_pos h, e]
    rfl
  · have h' : (stepMap b L p').app _ v ∉ (zeroPart b p').obj (op ⦋0⦌) := h
    rw [vertexBelow, dif_neg h', vertexBelow, dif_neg h]

theorem stepMap_cylinderProj :
    stepMap b L p' ≫ cylinderProj b p' = cylinderProj b (totalMap L b ≫ p') :=
  hom_ext_vertices fun v => by
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, cylinderProj_vertex, cylinderProj_vertex,
      vertexBelow_stepMap]

/-- The retractions commute with the maps of cylinders and pullbacks. -/
theorem retraction_comm {Φ : (cylinder (lowImage b (totalMap L b ≫ p')) : SSet.{u}) ⟶
      (total b F : SSet.{u})} {Φ' : (cylinder (lowImage b p') : SSet.{u}) ⟶
      (total b G : SSet.{u})}
    (hΦ₁ : Φ ≫ totalBase b F = cylinderProj b (totalMap L b ≫ p'))
    (hΦ₂ : (zeroPart b (totalMap L b ≫ p')).ι ≫ Φ =
      zeroLow b (totalMap L b ≫ p') ≫ (lowTotal b F).ι)
    (hΦ₃ : Φ ≫ totalPush b F = (cylinder (lowImage b (totalMap L b ≫ p'))).ι ≫ fst _ _ ≫ fst _ _)
    (hΦ'₁ : Φ' ≫ totalBase b G = cylinderProj b p')
    (hΦ'₂ : (zeroPart b p').ι ≫ Φ' = zeroLow b p' ≫ (lowTotal b G).ι)
    (hΦ'₃ : Φ' ≫ totalPush b G = (cylinder (lowImage b p')).ι ≫ fst _ _ ≫ fst _ _) :
    stepMap b L p' ≫ Φ' = Φ ≫ totalMap L b := by
  have hbase : (stepMap b L p' ≫ Φ') ≫ totalBase b G = (Φ ≫ totalMap L b) ≫ totalBase b G := by
    rw [Category.assoc, hΦ'₁, stepMap_cylinderProj, Category.assoc]
    exact hΦ₁.symm
  refine total_hom_ext_over_last b hbase (B := zeroPart b (totalMap L b ≫ p'))
    (fun k a ha => ?_) ?_ ?_
  · rw [Category.assoc, hΦ'₁, stepMap_cylinderProj]
    exact cylinderProj_last b _ k a ha
  · rw [← Category.assoc, ← zeroMap_ι, Category.assoc, hΦ'₂, ← Category.assoc (zeroMap b L p'),
      zeroMap_zeroLow, ← Category.assoc, hΦ₂, Category.assoc, Category.assoc, lowMap_ι]
  · rw [Category.assoc, hΦ'₃, Category.assoc, totalMap_totalPush, ← Category.assoc Φ, hΦ₃]
    rfl

end Naturality

/-- A vertical edge has pushed value in the class. -/
theorem totalPush_mem {W : ∀ i, (F.obj i) _⦋1⦌ → Prop}
    (hW : ∀ ⦃i j : I⦄ (f : i ⟶ j) (e), W i e → W j ((F.map f).app _ e))
    {e : (total b F : SSet.{u}) _⦋1⦌} (he : vertical W b e) :
    W _ ((totalPush b F).app _ e) := by
  rw [pushLast_app]
  exact hW _ _ he.2

/-- An edge over the last vertex with pushed value in the class is vertical. -/
theorem vertical_of_totalPush_mem {W : ∀ i, (F.obj i) _⦋1⦌ → Prop}
    (hW : ∀ ⦃i j : I⦄ (f : i ⟶ j) (e), W i e → W j ((F.map f).app _ e))
    {e : (total b F : SSet.{u}) _⦋1⦌}
    (hl : ∀ i, (SSet.stdSimplex.objEquiv ((totalBase b F).app _ e)).toOrderHom i =
      Fin.last n.len)
    (he : W _ ((totalPush b F).app _ e)) : vertical W b e := by
  refine ⟨⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ n (Fin.last _)),
    SSet.stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext hl)))⟩,
    ?_⟩
  rw [pushLast_app] at he
  have : IsIso (toLast b ((totalBase b F).app _ e)) := isIso_toLast b _ (hl _)
  exact mem_of_map_mem hW (toLast b ((totalBase b F).app _ e)) he

/-- An edge of the cylinder over `1` is sent over the last vertex, to an edge that is vertical
when its value lies in the class. -/
theorem vertical_retraction {P : SSet.{u}} (p : (total b F : SSet.{u}) ⟶ P)
    [Mono ((lowTotal b F).ι ≫ pushPair b p)] {W : ∀ i, (F.obj i) _⦋1⦌ → Prop}
    (hW : ∀ ⦃i j : I⦄ (f : i ⟶ j) (e), W i e → W j ((F.map f).app _ e))
    {Φ : (cylinder (lowImage b p) : SSet.{u}) ⟶ (total b F : SSet.{u})}
    (hΦ₁ : Φ ≫ totalBase b F = cylinderProj b p)
    (hΦ₃ : Φ ≫ totalPush b F = (cylinder (lowImage b p)).ι ≫ fst _ _ ≫ fst _ _)
    (x : (cylinder (lowImage b p) : SSet.{u}) _⦋1⦌)
    (hx : ∀ l, SSet.stdSimplex.asOrderHom x.1.2 l = 1)
    (hxW : W _ x.1.1.1) : vertical W b (Φ.app _ x) := by
  refine vertical_of_totalPush_mem b hW (fun i => ?_) ?_
  · rw [show (totalBase b F).app _ (Φ.app _ x) = (cylinderProj b p).app _ x from
      ConcreteCategory.congr_hom (NatTrans.congr_app hΦ₁ _) x]
    change vertexBelow b p _ = _
    rw [vertexBelow, dif_neg]
    intro h
    have h0 := h 0
    change SSet.stdSimplex.asOrderHom x.1.2 _ = 0 at h0
    rw [hx] at h0
    exact absurd h0 (by decide)
  · have e := ConcreteCategory.congr_hom (NatTrans.congr_app hΦ₃ (op ⦋1⦌)) x
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply] at e
    rw [e]
    exact hxW

/-- The two parts away from the last vertex embed jointly into a cofree simplicial set. -/
theorem exists_embedding (L : F ⟶ G) [∀ i, Mono (L.app i)] :
    ∃ (P : SSet.{u}) (p' : (total b G : SSet.{u}) ⟶ P),
      Mono ((lowTotal b G).ι ≫ pushPair b p') ∧
        Mono ((lowTotal b F).ι ≫ pushPair b (totalMap L b ≫ p')) := by
  let κ : Type u := Option (Σ m : SimplexCategory, (lowTotal b G : SSet.{u}).obj (op m))
  let e' : (lowTotal b G : SSet.{u}) ⟶ TangleGeneral.cofree κ :=
    TangleGeneral.cofreeLift fun m x => some ⟨m, x⟩
  have he' : Mono e' := by
    rw [NatTrans.mono_iff_mono_app]
    rintro ⟨m⟩
    rw [mono_iff_injective]
    intro x y h
    have h' := congrFun (congrFun h m) (𝟙 m)
    rw [TangleGeneral.cofreeLift_app_id, TangleGeneral.cofreeLift_app_id] at h'
    exact eq_of_heq (Sigma.mk.inj_iff.1 (Option.some.inj h')).2
  have := TangleGeneral.rlp_monomorphisms_from_cofree (κ := κ) (lowTotal b G).ι
    (inferInstanceAs (Mono _))
  have sq : CommSq e' (lowTotal b G).ι (Limits.terminal.from (TangleGeneral.cofree κ))
      (Limits.terminal.from _) := ⟨Limits.terminal.hom_ext _ _⟩
  let p' : (total b G : SSet.{u}) ⟶ TangleGeneral.cofree κ := sq.lift
  have hp' : (lowTotal b G).ι ≫ p' = e' := sq.fac_left
  have : Mono (lowMap b L) := mono_of_mono_fac (lowMap_ι b L)
  have eG : ((lowTotal b G).ι ≫ pushPair b p') ≫ snd _ _ = e' := by
    rw [Category.assoc, lift_snd, hp']
  have eF : ((lowTotal b F).ι ≫ pushPair b (totalMap L b ≫ p')) ≫ snd _ _ =
      lowMap b L ≫ e' := by
    rw [Category.assoc, lift_snd, ← hp', ← Category.assoc (lowMap b L), lowMap_ι, Category.assoc]
  exact ⟨_, p', mono_of_mono_fac eG, mono_of_mono_fac eF⟩

/-- **The step to the last vertex.** -/
theorem liftsInverting_totalMap_of_low (L : F ⟶ G) [∀ i, Mono (L.app i)]
    {W : ∀ i, (F.obj i) _⦋1⦌ → Prop}
    (hW : ∀ ⦃i j : I⦄ (f : i ⟶ j) (e), W i e → W j ((F.map f).app _ e))
    (hL : ∀ i, LiftsInverting (W i) (L.app i))
    (hLv : ∀ i, Function.Surjective ((L.app i).app (op ⦋0⦌)))
    (hlowv : Function.Surjective ((lowMap b L).app (op ⦋0⦌)))
    (hlow : LiftsInverting (fun e : (lowTotal b F : SSet.{u}) _⦋1⦌ => vertical W b e.1)
      (lowMap b L)) :
    LiftsInverting (vertical W b) (totalMap L b) := by
  obtain ⟨P, p', hG, hF⟩ := exists_embedding b L
  have : Mono (pairMap b L (P := P)) := by
    rw [NatTrans.mono_iff_mono_app]
    intro m
    rw [mono_iff_injective]
    intro x y h
    exact Prod.ext (injective_of_mono ((L.app _).app m) (congrArg Prod.fst h :))
      (congrArg Prod.snd h :)
  let p := totalMap L b ≫ p'
  let φ := Subcomplex.toRange ((lowTotal b F).ι ≫ pushPair b p)
  let φ' := Subcomplex.toRange ((lowTotal b G).ι ≫ pushPair b p')
  have : IsIso φ := inferInstanceAs (IsIso (Subcomplex.toRange ((lowTotal b F).ι ≫ pushPair b p)))
  have : IsIso φ' :=
    inferInstanceAs (IsIso (Subcomplex.toRange ((lowTotal b G).ι ≫ pushPair b p')))
  have hφ : lowMap b L ≫ φ' = φ ≫ restrictMap (pairMap b L) (lowImage_le b L p') := by
    rw [← cancel_mono (lowImage b p').ι, Category.assoc, Category.assoc]
    exact lowMap_pushPair b L p'
  obtain ⟨Φ, hΦ₁, hΦ₂, hΦ₃, hΦ₄⟩ := exists_retraction b p
  obtain ⟨Φ', hΦ'₁, hΦ'₂, hΦ'₃, hΦ'₄⟩ := exists_retraction b p'
  have hcyl : LiftsInverting (fun x => vertical W b (Φ.app _ x)) (stepMap b L p') := by
    refine liftsInverting_cylinderMap (pairMap b L) (lowImage_le b L p')
      (hlow.of_isIso φ φ' hφ) ((hL _).whiskerRight P) (fun a v ha => ?_) (fun a ha => ?_) ?_ ?_
    · obtain ⟨c, hc, rfl⟩ := ha
      obtain ⟨v, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective v
      fin_cases v
      · let x := (Subcomplex.homOfLE (cylinderBase_le (lowImage b p))).app _ (prism.app _
          ((lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0))).app _ (φ.app _ c)))
        have hx : x ∈ (zeroPart b p).obj (op ⦋1⦌) := fun _ => rfl
        have e : Φ.app _ x = ((zeroLow b p).app _ ⟨x, hx⟩).1 :=
          ConcreteCategory.congr_hom (NatTrans.congr_app hΦ₂ _) ⟨x, hx⟩
        rw [zeroLow_eq b p ⟨x, hx⟩ c rfl] at e
        exact e ▸ hc
      · exact vertical_retraction b p hW hΦ₁ hΦ₃ _ (fun _ => rfl) (totalPush_mem b hW hc)
    · obtain ⟨e, q, he, rfl⟩ := ha
      exact vertical_retraction b p hW hΦ₁ hΦ₃ _ (fun _ => rfl) he
    · intro y
      obtain ⟨c', hc'⟩ := ((isIso_iff_bijective (φ'.app (op ⦋0⦌))).1 inferInstance).2 y
      obtain ⟨c, rfl⟩ := hlowv c'
      have e := ConcreteCategory.congr_hom (NatTrans.congr_app hφ (op ⦋0⦌)) c
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.comp_app,
        ConcreteCategory.comp_apply] at e
      exact ⟨φ.app _ c, e.symm.trans hc'⟩
    · rintro ⟨y, q⟩
      obtain ⟨x, rfl⟩ := hLv _ y
      exact ⟨(x, q), rfl⟩
  exact hcyl.of_retract (R :=
    { i := Arrow.homMk (toCylinder b p) (toCylinder b p') (totalMap_toCylinder b L p').symm
      r := Arrow.homMk Φ Φ' (retraction_comm b L p' hΦ₁ hΦ₂ hΦ₃ hΦ'₁ hΦ'₂ hΦ'₃).symm
      retract := Arrow.hom_ext _ _ hΦ₄ hΦ'₄ }) fun E _ H hH x hx => hH _ hx

end InfinityCat.RelativeLocalization
