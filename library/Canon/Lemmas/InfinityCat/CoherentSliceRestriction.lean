import Canon.Lemmas.InfinityCat.AltSliceLeftFibration
import Canon.Lemmas.InfinityCat.CoherentAdjoinBottom
import Canon.Lemmas.InfinityCat.CoherentAdjunction
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.ArrowsFromSection
import Canon.Lemmas.InfinityCat.RelativeAdjoint.Initial
import Canon.Lemmas.InfinityCat.RelativeAdjoint.VerticalTransport

/-!
# Restriction of slices of a coherent nerve along a morphism

Let `C` be a simplicial category with Kan mapping objects and `f : r ⟶ s` a morphism.  A cylinder
in the coherent nerve that starts at `s` becomes one that starts at `r` by precomposition with
`f`, and this gives a map from the slice under `s` to the slice under `r`.  When precomposition
with `f` is a Kan fibration it is a left fibration; a strict fibre product of precompositions
gives one of slices.

## Main definitions and results

* `CoherentNerve.restrictSlice f`: the map of slices.
* `CoherentNerve.leftFibrations_restrictSlice`: it is a left fibration.
* `CoherentNerve.existsUnique_lift_restrictSlice`: the fibre product.
-/

universe w v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite HomotopicalAlgebra SSet.modelCategoryQuillen InfinityCat

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- The slice of the coherent nerve under an object. -/
noncomputable abbrev underSlice (s : C) : SSet.{max u v} :=
  altSlice (SSet.const (vertexOf s) : (Δ[0] : SSet.{max u v}) ⟶ SimplicialNerve C)

open AdjoinBottom

/-- The square of a cylinder over a prism, with the direction of the prism first. -/
abbrev prismSquare (B : SSet.{w}) :
    Δ[1] ⊗ (Δ[1] ⊗ B) ⟶ ((Δ[0] : SSet.{w}) ⊗ (Δ[1] ⊗ B)) ⊗ Δ[1] :=
  lift (lift (SSet.stdSimplex.isTerminalObj₀.from _) (lift (fst _ _) (snd _ _ ≫ snd _ _)))
    (snd _ _ ≫ fst _ _)

/-- The cylinder over a prism of a square with the direction of the prism first. -/
abbrev squarePrism (B : SSet.{w}) :
    ((Δ[0] : SSet.{w}) ⊗ (Δ[1] ⊗ B)) ⊗ Δ[1] ⟶ Δ[1] ⊗ (Δ[1] ⊗ B) :=
  lift (fst _ _ ≫ snd _ _ ≫ fst _ _) (lift (snd _ _) (fst _ _ ≫ snd _ _ ≫ snd _ _))

/-- The cylinder with its direction first. -/
abbrev cylinderFirst (B : SSet.{w}) : ((Δ[0] : SSet.{w}) ⊗ B) ⊗ Δ[1] ⟶ Δ[1] ⊗ B :=
  lift (snd _ _) (fst _ _ ≫ snd _ _)

/-- The cylinder with its direction last. -/
abbrev cylinderLast (B : SSet.{w}) : Δ[1] ⊗ B ⟶ ((Δ[0] : SSet.{w}) ⊗ B) ⊗ Δ[1] :=
  lift (lift (SSet.stdSimplex.isTerminalObj₀.from _) (snd _ _)) (fst _ _)

/-- A simplicial set as its product with a point. -/
abbrev withPoint (B : SSet.{w}) : B ⟶ (Δ[0] : SSet.{w}) ⊗ B :=
  lift (SSet.stdSimplex.isTerminalObj₀.from _) (𝟙 _)

@[reassoc]
theorem squarePrism_prismSquare (B : SSet.{w}) :
    squarePrism B ≫ prismSquare B = 𝟙 _ := by
  simp only [comp_lift, lift_fst, lift_snd_assoc, lift_snd]
  refine hom_ext _ _ (hom_ext _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
    (hom_ext _ _ ?_ ?_)) ?_ <;>
      simp only [lift_fst, lift_snd, Category.assoc, Category.id_comp]

section Components

/-! Maps between products, compared by their components. -/

variable {A B : SSet.{w}}

@[reassoc]
theorem endIncl_zero_prismSquare :
    Δ[1] ◁ endIncl 0 B ≫ prismSquare B = withPoint _ ≫ SSet.ι₀ := by
  simp only [SSet.ι₀, comp_lift, whiskerLeft_fst, whiskerLeft_snd_assoc, lift_snd, lift_fst,
    Category.comp_id, SSet.comp_const, lift_fst_snd]
  congr 2

@[reassoc]
theorem endIncl_one_prismSquare :
    Δ[1] ◁ endIncl 1 B ≫ prismSquare B = withPoint _ ≫ SSet.ι₁ := by
  simp only [SSet.ι₁, comp_lift, whiskerLeft_fst, whiskerLeft_snd_assoc, lift_snd, lift_fst,
    Category.comp_id, SSet.comp_const, lift_fst_snd]
  congr 2

@[reassoc]
theorem endIncl_zero_cylinderLast : endIncl 0 B ≫ cylinderLast B = withPoint _ ≫ SSet.ι₀ := by
  simp only [SSet.ι₀, comp_lift, lift_snd, lift_fst, Category.comp_id, SSet.comp_const]
  congr 2

@[reassoc]
theorem endIncl_one_cylinderLast : endIncl 1 B ≫ cylinderLast B = withPoint _ ≫ SSet.ι₁ := by
  simp only [SSet.ι₁, comp_lift, lift_snd, lift_fst, Category.comp_id, SSet.comp_const]
  congr 2

@[reassoc]
theorem endIncl_prismSquare :
    endIncl 0 (Δ[1] ⊗ B) ≫ prismSquare B = cylinderLast B ≫ (Δ[0] ◁ endIncl 0 B) ▷ Δ[1] := by
  simp only [comp_lift, lift_fst, lift_snd_assoc, Category.comp_id, SSet.comp_const,
    lift_whiskerRight, lift_whiskerLeft, Category.id_comp]
  congr 2

@[reassoc]
theorem cylinderLast_naturality (i : A ⟶ B) :
    cylinderLast A ≫ (Δ[0] ◁ i) ▷ Δ[1] = Δ[1] ◁ i ≫ cylinderLast B := by
  simp only [comp_lift, lift_whiskerRight, lift_whiskerLeft, whiskerLeft_fst, whiskerLeft_snd]
  congr 2

@[reassoc]
theorem prismSquare_naturality (i : A ⟶ B) :
    prismSquare A ≫ (Δ[0] ◁ Δ[1] ◁ i) ▷ Δ[1] = Δ[1] ◁ Δ[1] ◁ i ≫ prismSquare B := by
  simp only [comp_lift, lift_whiskerRight, lift_whiskerLeft, whiskerLeft_fst, whiskerLeft_snd,
    whiskerLeft_snd_assoc, Category.assoc]
  congr 2

@[reassoc]
theorem squarePrism_naturality (i : A ⟶ B) :
    (Δ[0] ◁ Δ[1] ◁ i) ▷ Δ[1] ≫ squarePrism B = squarePrism A ≫ Δ[1] ◁ Δ[1] ◁ i := by
  simp only [comp_lift, lift_whiskerLeft, whiskerLeft_fst, whiskerLeft_snd,
    whiskerLeft_snd_assoc, whiskerRight_fst_assoc, whiskerRight_snd, Category.assoc]

@[reassoc]
theorem cylinderFirst_cylinderLast : cylinderFirst B ≫ cylinderLast B = 𝟙 _ := by
  simp only [comp_lift, lift_fst, lift_snd]
  refine hom_ext _ _ (hom_ext _ _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) ?_) ?_ <;>
    simp only [lift_fst, lift_snd, Category.id_comp]

@[reassoc]
theorem endIncl_squarePrism :
    (Δ[0] ◁ endIncl 0 B) ▷ Δ[1] ≫ squarePrism B = cylinderFirst B ≫ endIncl 0 _ := by
  simp only [comp_lift, whiskerRight_fst_assoc, whiskerLeft_snd_assoc, whiskerRight_snd, lift_fst,
    lift_snd, SSet.comp_const, Category.comp_id]

@[reassoc]
theorem ι₀_squarePrism : SSet.ι₀ ≫ squarePrism B = snd _ _ ≫ Δ[1] ◁ endIncl 0 B := by
  simp only [comp_lift, SSet.ι₀, lift_fst_assoc, lift_snd, Category.id_comp]
  refine hom_ext _ _ ?_ (hom_ext _ _ ?_ ?_) <;> simp only [lift_fst, lift_snd, Category.assoc,
    whiskerLeft_fst, whiskerLeft_snd_assoc, SSet.comp_const, Category.comp_id]

@[reassoc]
theorem ι₁_squarePrism : SSet.ι₁ ≫ squarePrism B = snd _ _ ≫ Δ[1] ◁ endIncl 1 B := by
  simp only [comp_lift, SSet.ι₁, lift_fst_assoc, lift_snd, Category.id_comp]
  refine hom_ext _ _ ?_ (hom_ext _ _ ?_ ?_) <;> simp only [lift_fst, lift_snd, Category.assoc,
    whiskerLeft_fst, whiskerLeft_snd_assoc, SSet.comp_const, Category.comp_id]

end Components

/-- A simplicial functor takes the vertex of an object to that of its image. -/
theorem vertexOf_mapOfEnriched {D : Type u} [Category.{v} D] [SimplicialCategory D]
    (G : EnrichedFunctor SSet.{v} C D) (x : C) :
    (mapOfEnriched G).app _ (vertexOf x) = vertexOf (G.obj x) := by
  refine enrichedFunctor_ext_of_sigma fun i j e s => ?_
  refine congrArg (fun p => (⟨G.obj x, G.obj x, p⟩ : Σ X Y : D, (sHom X Y).obj e)) ?_
  exact ((map_app_constSimplex G (𝟙 x) e).trans
    (congrArg (constSimplex · e) ((underlying G).map_id x)))

variable {K K' : SSet.{max u v}} {o r s : C} (f : r ⟶ s)

/-- A cylinder that starts at `o` is constant over `0`. -/
theorem bot_of_ι₀ (G : K ⊗ Δ[1] ⟶ SimplicialNerve C) (hG : SSet.ι₀ ≫ G = SSet.const (vertexOf o))
    (d : SimplexCategoryᵒᵖ) (x : (K ⊗ Δ[1] : SSet.{max u v}).obj d)
    (hx : ∀ a, thr.{v, max u v} (snd K Δ[1]) x a = 0) :
    G.app d x = (SimplicialNerve C).map (SimplexCategory.const d.unop ⦋0⦌ 0).op (vertexOf o) := by
  rw [show x = SSet.ι₀.app d x.1 from Prod.ext rfl (asOrderHom_injective fun l => hx ⟨l⟩)]
  exact congrArg (fun φ : K ⟶ SimplicialNerve C => φ.app d x.1) hG

/-- A cylinder that starts at `o`, with the further object at its beginning. -/
noncomputable def markedLift (G : K ⊗ Δ[1] ⟶ SimplicialNerve C)
    (hG : SSet.ι₀ ≫ G = SSet.const (vertexOf o)) : K ⊗ Δ[1] ⟶ SimplicialNerve (Obj o) :=
  (existsUnique_lift (snd K Δ[1]) G (bot_of_ι₀ G hG)).choose

theorem isMarked_markedLift (G : K ⊗ Δ[1] ⟶ SimplicialNerve C)
    (hG : SSet.ι₀ ≫ G = SSet.const (vertexOf o)) : IsMarked (snd K Δ[1]) (markedLift G hG) :=
  (existsUnique_lift (snd K Δ[1]) G (bot_of_ι₀ G hG)).choose_spec.1.1

theorem markedLift_incl (G : K ⊗ Δ[1] ⟶ SimplicialNerve C)
    (hG : SSet.ι₀ ≫ G = SSet.const (vertexOf o)) :
    markedLift G hG ≫ mapOfEnriched (incl o) = G :=
  (existsUnique_lift (snd K Δ[1]) G (bot_of_ι₀ G hG)).choose_spec.1.2

theorem eq_markedLift {G : K ⊗ Δ[1] ⟶ SimplicialNerve C}
    (hG : SSet.ι₀ ≫ G = SSet.const (vertexOf o)) {h : K ⊗ Δ[1] ⟶ SimplicialNerve (Obj o)}
    (hh : IsMarked (snd K Δ[1]) h) (e : h ≫ mapOfEnriched (incl o) = G) :
    h = markedLift G hG :=
  hh.eq (isMarked_markedLift G hG) (e.trans (markedLift_incl G hG).symm)

/-- The beginning of a marked lift is the further object. -/
theorem ι₀_markedLift (G : K ⊗ Δ[1] ⟶ SimplicialNerve C)
    (hG : SSet.ι₀ ≫ G = SSet.const (vertexOf o)) :
    SSet.ι₀ ≫ markedLift G hG = SSet.const (vertexOf (C := Obj o) none) := by
  refine ((isMarked_markedLift G hG).comp _ SSet.ι₀).eq (fun d x a => ?_) ?_
  · exact iff_of_true rfl rfl
  · rw [Category.assoc, markedLift_incl, hG, SSet.const_comp]
    exact congrArg SSet.const (vertexOf_mapOfEnriched (incl o) none).symm

/-- Away from the further object precomposition changes nothing. -/
theorem comp_restrict_incl {τ : K ⟶ Δ[1]} {h : K ⟶ SimplicialNerve (Obj s)} (hh : IsMarked τ h)
    (hτ : ∀ (d : SimplexCategoryᵒᵖ) (x : K.obj d) a, thr.{v, max u v} τ x a = 1) :
    h ≫ mapOfEnriched (restrict f) ≫ mapOfEnriched (incl r) = h ≫ mapOfEnriched (incl s) := by
  ext d x
  refine enrichedFunctor_ext_of_sigma fun i j e z => ?_
  have hi : (h.app d x).obj i ≠ none := fun hn => absurd ((hτ d x i.as).symm.trans
    ((hh d x i.as).1 hn)) (by decide)
  have hj : (h.app d x).obj j ≠ none := fun hn => absurd ((hτ d x j.as).symm.trans
    ((hh d x j.as).1 hn)) (by decide)
  suffices key : ∀ (X Y : Option C), X ≠ none → Y ≠ none →
      ∀ w : ((subcategory s).hom X Y).obj e,
      (⟨X.getD r, Y.getD r, (restrictApp f X Y e w).1⟩ : Σ A B : C, (sHom A B).obj e) =
        ⟨X.getD s, Y.getD s, w.1⟩ from key _ _ hi hj _
  intro X Y hX hY w
  match X, Y with
  | some _, some _ => rfl
  | none, _ => exact absurd rfl hX
  | some _, none => exact absurd rfl hY

/-- A cylinder that starts at `s`, precomposed with `f` at its beginning. -/
noncomputable def restrictCylinder (G : K ⊗ Δ[1] ⟶ SimplicialNerve C)
    (hG : SSet.ι₀ ≫ G = SSet.const (vertexOf s)) : K ⊗ Δ[1] ⟶ SimplicialNerve C :=
  markedLift G hG ≫ mapOfEnriched (restrict f) ≫ mapOfEnriched (incl r)

/-- The precomposed cylinder starts at `r`. -/
theorem ι₀_restrictCylinder (G : K ⊗ Δ[1] ⟶ SimplicialNerve C)
    (hG : SSet.ι₀ ≫ G = SSet.const (vertexOf s)) :
    SSet.ι₀ ≫ restrictCylinder f G hG = SSet.const (vertexOf r) := by
  rw [restrictCylinder, ← Category.assoc, ι₀_markedLift, ← Category.assoc, SSet.const_comp,
    SSet.const_comp]
  exact congrArg SSet.const ((congrArg ((mapOfEnriched (incl r)).app _)
    (vertexOf_mapOfEnriched (restrict f) none)).trans (vertexOf_mapOfEnriched (incl r) none))

/-- The precomposed cylinder has the same end. -/
theorem ι₁_restrictCylinder (G : K ⊗ Δ[1] ⟶ SimplicialNerve C)
    (hG : SSet.ι₀ ≫ G = SSet.const (vertexOf s)) :
    SSet.ι₁ ≫ restrictCylinder f G hG = SSet.ι₁ ≫ G := by
  rw [restrictCylinder, ← Category.assoc, comp_restrict_incl f
    ((isMarked_markedLift G hG).comp _ SSet.ι₁) fun _ _ _ => rfl, Category.assoc, markedLift_incl]

/-- Precomposition is natural in the base of the cylinder. -/
theorem comp_restrictCylinder (i : K' ⟶ K) (G : K ⊗ Δ[1] ⟶ SimplicialNerve C)
    (hG : SSet.ι₀ ≫ G = SSet.const (vertexOf s)) :
    i ▷ Δ[1] ≫ restrictCylinder f G hG =
      restrictCylinder f (i ▷ Δ[1] ≫ G)
        (by rw [SSet.ι₀_comp_assoc, hG, SSet.comp_const]) := by
  rw [restrictCylinder, restrictCylinder, ← Category.assoc]
  refine congrArg (· ≫ _) (eq_markedLift _ ?_ (by rw [Category.assoc, markedLift_incl]))
  exact (whiskerRight_snd i Δ[1]) ▸ (isMarked_markedLift G hG).comp _ (i ▷ Δ[1])

theorem restrictCylinder_congr {G G' : K ⊗ Δ[1] ⟶ SimplicialNerve C} (h : G = G')
    (hG : SSet.ι₀ ≫ G = SSet.const (vertexOf s)) :
    restrictCylinder f G hG = restrictCylinder f G' (h ▸ hG) := by
  subst h
  rfl

/-- **Restriction of slices along a morphism.** -/
noncomputable def restrictSlice : underSlice s ⟶ underSlice r where
  app n := ↾fun x => ⟨(restrictCylinder f x.1.1 (x.2.1.trans (SSet.comp_const _ _)), x.1.2),
    (ι₀_restrictCylinder f _ _).trans (SSet.comp_const _ _).symm,
    (ι₁_restrictCylinder f _ _).trans x.2.2⟩
  naturality n m θ := by
    ext x
    exact altSlice.obj_ext (comp_restrictCylinder f _ x.1.1 _).symm rfl

variable {Z : SSet.{max u v}}

/-- Restriction of a map to the slice. -/
theorem lift_restrictSlice (G : ((Δ[0] : SSet.{max u v}) ⊗ Z) ⊗ Δ[1] ⟶ SimplicialNerve C)
    (v : Z ⟶ SimplicialNerve C) (h₀ : SSet.ι₀ ≫ G = fst _ Z ≫ SSet.const (vertexOf s))
    (h₁ : SSet.ι₁ ≫ G = snd _ Z ≫ v) :
    altSlice.lift G v h₀ h₁ ≫ restrictSlice f =
      altSlice.lift (restrictCylinder f G (h₀.trans (SSet.comp_const _ _))) v
        ((ι₀_restrictCylinder f _ _).trans (SSet.comp_const _ _).symm)
        ((ι₁_restrictCylinder f _ _).trans h₁) := by
  ext n z
  exact altSlice.obj_ext (comp_restrictCylinder f _ G _).symm rfl

section Fibration

/-- The marked lift of a precomposed cylinder is the precomposed marked lift. -/
theorem markedLift_restrict (G : K ⊗ Δ[1] ⟶ SimplicialNerve C)
    (hG : SSet.ι₀ ≫ G = SSet.const (vertexOf s)) :
    markedLift G hG ≫ mapOfEnriched (restrict f) =
      markedLift (restrictCylinder f G hG) (ι₀_restrictCylinder f G hG) :=
  eq_markedLift _ ((isMarked_markedLift G hG).restrict f) (Category.assoc _ _ _)

theorem markedLift_congr {G G' : K ⊗ Δ[1] ⟶ SimplicialNerve C} (h : G = G')
    (hG : SSet.ι₀ ≫ G = SSet.const (vertexOf o)) : markedLift G hG = markedLift G' (h ▸ hG) := by
  subst h
  rfl

theorem comp_markedLift (i : K' ⟶ K) (G : K ⊗ Δ[1] ⟶ SimplicialNerve C)
    (hG : SSet.ι₀ ≫ G = SSet.const (vertexOf o)) :
    i ▷ Δ[1] ≫ markedLift G hG =
      markedLift (i ▷ Δ[1] ≫ G) (by rw [SSet.ι₀_comp_assoc, hG, SSet.comp_const]) := by
  refine eq_markedLift _ ?_ (by rw [Category.assoc, markedLift_incl])
  exact (whiskerRight_snd i Δ[1]) ▸ (isMarked_markedLift G hG).comp _ (i ▷ Δ[1])

/-- Restrictions compose. -/
theorem restrictSlice_comp {m : C} (g : s ⟶ m) :
    restrictSlice g ≫ restrictSlice f = restrictSlice (f ≫ g) := by
  ext n x
  refine altSlice.obj_ext ?_ rfl
  have hx := x.2.1.trans (SSet.comp_const _ _)
  change restrictCylinder f (restrictCylinder g x.1.1 hx) _ = restrictCylinder (f ≫ g) x.1.1 hx
  change markedLift (restrictCylinder g x.1.1 hx) _ ≫ _ ≫ _ = markedLift x.1.1 hx ≫ _ ≫ _
  rw [← markedLift_restrict, Category.assoc, ← Category.assoc (mapOfEnriched (restrict g)),
    ← mapOfEnriched_comp, restrict_comp]

/-- A marked lift is marked by the end `1` at that end. -/
theorem isMarked_ι₁_markedLift (G : K ⊗ Δ[1] ⟶ SimplicialNerve C)
    (hG : SSet.ι₀ ≫ G = SSet.const (vertexOf o)) (i : K' ⟶ K) :
    IsMarked (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1))
      (i ≫ SSet.ι₁ ≫ markedLift G hG) := by
  have h := (isMarked_markedLift G hG).comp _ (i ≫ SSet.ι₁)
  rwa [Category.assoc, Category.assoc, SSet.ι₁_snd, SSet.comp_const] at h

variable [∀ X Y : C, SSet.KanComplex (sHom X Y)] [∀ y : C, Fibration (sPrecomp f y)]

/-- Homotopies lift along a restriction, relative to a subobject and to their beginning. -/
theorem exists_homotopy_lift_restrictSlice {B : SSet.{max u v}} (A : B.Subcomplex)
    (g : Δ[1] ⊗ (A : SSet.{max u v}) ⟶ underSlice s) (w : B ⟶ underSlice s)
    (v : Δ[1] ⊗ B ⟶ underSlice r) (hg : g ≫ restrictSlice f = Δ[1] ◁ A.ι ≫ v)
    (hw : w ≫ restrictSlice f = endIncl 0 B ≫ v)
    (hgw : endIncl 0 (A : SSet.{max u v}) ≫ g = A.ι ≫ w) :
    ∃ l : Δ[1] ⊗ B ⟶ underSlice s,
      Δ[1] ◁ A.ι ≫ l = g ∧ endIncl 0 B ≫ l = w ∧ l ≫ restrictSlice f = v := by
  obtain ⟨G, vA, hG₀, hG₁, rfl⟩ := altSlice.exists_lift_eq g
  obtain ⟨W, vW, hW₀, hW₁, rfl⟩ := altSlice.exists_lift_eq w
  obtain ⟨V, vV, hV₀, hV₁, rfl⟩ := altSlice.exists_lift_eq v
  rw [lift_restrictSlice, altSlice.comp_lift] at hg hw
  obtain ⟨hGV, hvA⟩ := altSlice.eq_of_lift_eq hg
  obtain ⟨hWV, hvW⟩ := altSlice.eq_of_lift_eq hw
  rw [altSlice.comp_lift, altSlice.comp_lift] at hgw
  obtain ⟨hGW, -⟩ := altSlice.eq_of_lift_eq hgw
  have hG₀' := hG₀.trans (SSet.comp_const _ _)
  have hW₀' := hW₀.trans (SSet.comp_const _ _)
  have hV₀' := hV₀.trans (SSet.comp_const _ _)
  have := fun x y : Obj s => AdjoinBottom.kanComplex_hom s x y
  have := fun x y : Obj r => AdjoinBottom.kanComplex_hom r x y
  have hq : SSet.InnerFibration (mapOfEnriched (restrict f)) :=
    innerFibration_mapOfEnriched _ (fibration_restrict_map f)
  -- the end `1` of the target, away from the further object
  obtain ⟨t, ⟨ht, htv⟩, -⟩ := existsUnique_lift (o := s) (SSet.const
    (SSet.stdSimplex.obj₀Equiv.symm 1)) vV fun d x hx => absurd (hx ⟨0⟩) (one_ne_zero (α := Fin 2))
  have ht' : ∀ {K : SSet.{max u v}} (i : K ⟶ Δ[1] ⊗ B),
      IsMarked (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (i ≫ t) := fun i =>
    (SSet.comp_const i _) ▸ ht.comp _ i
  have hends : ∀ {K : SSet.{max u v}} (h : K ⟶ SimplicialNerve (Obj r))
      (h' : K ⟶ SimplicialNerve (Obj s)),
      IsMarked (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) h →
      IsMarked (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) h' →
      h ≫ mapOfEnriched (incl r) = h' ≫ mapOfEnriched (incl s) →
        h' ≫ mapOfEnriched (restrict f) = h := fun h h' hh hh' e =>
    (hh'.restrict f).eq hh (by rw [Category.assoc, comp_restrict_incl f hh' fun _ _ _ => rfl, e])
  obtain ⟨ends, he₀, he₁⟩ : ∃ ends : Fin 2 → (Δ[1] ⊗ B ⟶ SimplicialNerve (Obj s)),
      ends 0 = SSet.const (vertexOf (C := Obj s) none) ∧ ends 1 = t :=
    ⟨![SSet.const (vertexOf (C := Obj s) none), t], rfl, rfl⟩
  obtain ⟨H, hHq, hHu, hHc, hHa⟩ := exists_lift_square_zero_of_source
    (q := mapOfEnriched (restrict f)) A ends (prismSquare A ≫ markedLift G hG₀')
    (cylinderLast B ≫ markedLift W hW₀') (prismSquare B ≫ markedLift V hV₀')
    (fun ε => by
      match ε with
      | 0 => rw [endIncl_zero_prismSquare_assoc, ι₀_markedLift, he₀, SSet.comp_const,
          SSet.comp_const]
      | 1 =>
        rw [endIncl_one_prismSquare_assoc, he₁]
        refine (isMarked_ι₁_markedLift G hG₀' _).eq (ht' _) ?_
        rw [Category.assoc, Category.assoc, Category.assoc, markedLift_incl, htv, hG₁,
          lift_snd_assoc, Category.id_comp, hvA])
    (fun ε => by
      match ε with
      | 0 => rw [endIncl_zero_cylinderLast_assoc, ι₀_markedLift, he₀, SSet.comp_const,
          SSet.comp_const]
      | 1 =>
        rw [endIncl_one_cylinderLast_assoc, he₁]
        refine (ht' _).eq (isMarked_ι₁_markedLift W hW₀' _) ?_
        rw [Category.assoc, Category.assoc, Category.assoc, markedLift_incl, htv, hW₁,
          lift_snd_assoc, Category.id_comp, hvW])
    (by
      refine IsMarked.eq (τ := fst _ _)
        (by
          have := (isMarked_markedLift G hG₀').comp _ (endIncl 0 _ ≫ prismSquare _)
          rwa [Category.assoc, Category.assoc, lift_snd, lift_snd_assoc, Category.id_comp] at this)
        (by
          have := (isMarked_markedLift W hW₀').comp _ (Δ[1] ◁ A.ι ≫ cylinderLast B)
          rwa [Category.assoc, Category.assoc, lift_snd, whiskerLeft_fst] at this) ?_
      rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, markedLift_incl,
        markedLift_incl, endIncl_prismSquare_assoc, hGW, cylinderLast_naturality_assoc])
    (fun ε => by
      match ε with
      | 0 =>
        rw [endIncl_zero_prismSquare_assoc, ι₀_markedLift, he₀, SSet.comp_const]
        exact (SSet.const_comp _ _).trans (congrArg SSet.const (vertexOf_mapOfEnriched _ _))
      | 1 =>
        rw [endIncl_one_prismSquare_assoc, he₁]
        refine hends _ t (isMarked_ι₁_markedLift V hV₀' _) ht ?_
        rw [Category.assoc, Category.assoc, markedLift_incl, htv, hV₁, lift_snd_assoc,
          Category.id_comp])
    (by rw [Category.assoc, markedLift_restrict, markedLift_congr hGV, ← comp_markedLift,
      prismSquare_naturality_assoc])
    (by rw [Category.assoc, markedLift_restrict, markedLift_congr hWV, ← comp_markedLift,
      endIncl_prismSquare_assoc])
    fun b => by
      rw [he₀, ← SSet.comp_const (snd (Δ[1] : SSet.{max u v}) B), cylinderEdge_snd]
      exact isCoCartesianEdge_σ_zero' hq _
  -- back to the slice
  have hL₀ : SSet.ι₀ ≫ squarePrism B ≫ H ≫ mapOfEnriched (incl s) =
      fst _ _ ≫ SSet.const (vertexOf s) := by
    rw [ι₀_squarePrism_assoc, reassoc_of% (hHu 0), he₀, SSet.const_comp, SSet.comp_const,
      SSet.comp_const]
    exact congrArg SSet.const (vertexOf_mapOfEnriched (incl s) none)
  have hL₁ : SSet.ι₁ ≫ squarePrism B ≫ H ≫ mapOfEnriched (incl s) = snd _ _ ≫ vV := by
    rw [ι₁_squarePrism_assoc, reassoc_of% (hHu 1), he₁, htv]
  have hHm : IsMarked (snd _ _) (squarePrism B ≫ H) := fun d x a => by
    have := isMarked_markedLift V hV₀' d x a
    rw [← Category.id_comp (markedLift V hV₀'), ← squarePrism_prismSquare, Category.assoc,
      ← hHq] at this
    exact this
  refine ⟨altSlice.lift (squarePrism B ≫ H ≫ mapOfEnriched (incl s)) vV hL₀ hL₁, ?_, ?_, ?_⟩
  · rw [altSlice.comp_lift]
    congr 1
    · rw [squarePrism_naturality_assoc, reassoc_of% hHc, markedLift_incl,
        squarePrism_prismSquare_assoc]
    · exact hvA.symm
  · rw [altSlice.comp_lift]
    congr 1
    · rw [endIncl_squarePrism_assoc, reassoc_of% hHa, markedLift_incl,
        cylinderFirst_cylinderLast_assoc]
    · exact hvW.symm
  · rw [lift_restrictSlice]
    congr 1
    rw [restrictCylinder, ← eq_markedLift _ hHm (Category.assoc _ _ _), Category.assoc,
      reassoc_of% hHq, markedLift_incl, squarePrism_prismSquare_assoc]

/-- **Restriction along a morphism with fibrant precomposition is a left fibration.** -/
theorem leftFibrations_restrictSlice : SSet.leftFibrations (restrictSlice f) :=
  SSet.leftFibrations_of_homotopy_lift _ fun _ => exists_homotopy_lift_restrictSlice f

end Fibration

section Pairing

variable {ι : Type w} {σ : ι → C} {m : C} {f : ∀ i, r ⟶ σ i} {g : r ⟶ m} {p : ∀ i, σ i ⟶ m}
  (hp : ∀ (y : C) (d : SimplexCategoryᵒᵖ) (z : (sHom r y).obj d) (w : ∀ i, (sHom (σ i) y).obj d),
    (∀ i, sComp (constSimplex (f i) d) (w i) = z) →
      ∃! x : (sHom m y).obj d,
        sComp (constSimplex g d) x = z ∧ ∀ i, sComp (constSimplex (p i) d) x = w i)

include hp in
/-- **A strict fibre product of precompositions gives one of slices.** -/
theorem existsUnique_lift_restrictSlice (z : Z ⟶ underSlice r) (ws : ∀ i, Z ⟶ underSlice (σ i))
    (hw : ∀ i, ws i ≫ restrictSlice (f i) = z) :
    ∃! e : Z ⟶ underSlice m,
      e ≫ restrictSlice g = z ∧ ∀ i, e ≫ restrictSlice (p i) = ws i := by
  obtain ⟨G, v, hG₀, hG₁, rfl⟩ := altSlice.exists_lift_eq z
  choose Gs vs hGs₀ hGs₁ hGs using fun i => altSlice.exists_lift_eq (ws i)
  simp only [← hGs, lift_restrictSlice] at hw
  have hG₀' := hG₀.trans (SSet.comp_const _ _)
  have hGs₀' := fun i => (hGs₀ i).trans (SSet.comp_const _ _)
  obtain ⟨e, ⟨heg, hep⟩, huniq⟩ := existsUnique_pairing hp (markedLift G hG₀')
    (fun i => markedLift (Gs i) (hGs₀' i)) fun i => by
      rw [markedLift_restrict, markedLift_congr (altSlice.eq_of_lift_eq (hw i)).1]
  have hem : IsMarked (snd _ _) e := fun d x a => by
    have := isMarked_markedLift G hG₀' d x a
    rw [← heg] at this
    exact this
  have he₀ : SSet.ι₀ ≫ e = SSet.const (vertexOf (C := Obj m) none) := by
    obtain ⟨e', -, hu⟩ := existsUnique_pairing hp
      (SSet.const (vertexOf (C := Obj r) none) : (Δ[0] : SSet.{max u v}) ⊗ Z ⟶ _)
      (fun i => SSet.const (vertexOf (C := Obj (σ i)) none))
      fun _ => (SSet.const_comp _ _).trans (congrArg SSet.const (vertexOf_mapOfEnriched _ _))
    refine (hu _ ⟨?_, fun i => ?_⟩).trans (hu _ ⟨?_, fun i => ?_⟩).symm
    · rw [Category.assoc, heg, ι₀_markedLift]
    · rw [Category.assoc, hep i, ι₀_markedLift]
    · exact (SSet.const_comp _ _).trans (congrArg SSet.const (vertexOf_mapOfEnriched _ _))
    · exact (SSet.const_comp _ _).trans (congrArg SSet.const (vertexOf_mapOfEnriched _ _))
  have hL₀ : SSet.ι₀ ≫ e ≫ mapOfEnriched (incl m) = fst _ _ ≫ SSet.const (vertexOf m) := by
    rw [← Category.assoc, he₀, SSet.const_comp, SSet.comp_const]
    exact congrArg SSet.const (vertexOf_mapOfEnriched (incl m) none)
  have hL₁ : SSet.ι₁ ≫ e ≫ mapOfEnriched (incl m) = snd _ _ ≫ v := by
    rw [← Category.assoc, ← comp_restrict_incl g (hem.comp _ SSet.ι₁) fun _ _ _ => rfl,
      Category.assoc, reassoc_of% heg, markedLift_incl, hG₁]
  refine ⟨altSlice.lift (e ≫ mapOfEnriched (incl m)) v hL₀ hL₁, ⟨?_, fun i => ?_⟩,
    fun e' he' => ?_⟩
  · rw [lift_restrictSlice]
    congr 1
    rw [restrictCylinder, ← eq_markedLift _ hem rfl, reassoc_of% heg, markedLift_incl]
  · rw [lift_restrictSlice, ← hGs i]
    congr 1
    · rw [restrictCylinder, ← eq_markedLift _ hem rfl, reassoc_of% (hep i), markedLift_incl]
    · exact (altSlice.eq_of_lift_eq (hw i)).2.symm
  · obtain ⟨G', v', hG'₀, hG'₁, rfl⟩ := altSlice.exists_lift_eq e'
    simp only [lift_restrictSlice, ← hGs] at he'
    obtain ⟨hG', hv'⟩ := altSlice.eq_of_lift_eq he'.1
    have hG'₀' := hG'₀.trans (SSet.comp_const _ _)
    have := huniq (markedLift G' hG'₀') ⟨by rw [markedLift_restrict, markedLift_congr hG'],
      fun i => by rw [markedLift_restrict, markedLift_congr (altSlice.eq_of_lift_eq (he'.2 i)).1]⟩
    congr 1
    rw [← this, markedLift_incl]

end Pairing

end CoherentNerve
