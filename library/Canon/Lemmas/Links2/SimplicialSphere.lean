/-
The simplicial sphere as the quotient of a simplicial cube by its boundary.
-/
import Canon.AlgebraicTopology.Quasicategory.HomotopyGroups
import Canon.AlgebraicTopology.Spectrum.Symmetric.NonSymmetric

/-!
# Cubes and simplicial spheres

The simplicial sphere `Sⁿ` is the `n`-th smash power of the circle `Δ[1]/∂Δ[1]`. Since the smash
product of two quotients is the quotient of the product, it is the cube `Δ[1]ⁿ` with its boundary
collapsed to the base point. The iterated suspensions of `S⁰` that are the levels of its suspension
spectrum are the same spheres.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Limits

universe u

namespace Published2.SimplicialSphere

open SSet (Subcomplex)

variable {K L : SSet.{u}} {A : K.Subcomplex} {B : L.Subcomplex} {X Y : PointedSSet.{u}}
  {p : K ⟶ X.right} {q : L ⟶ Y.right}

/-- The pointed simplicial set `X` is the quotient of `K` that collapses `A` to the base point. -/
abbrev IsQuotient (A : K.Subcomplex) (p : K ⟶ X.right) : Prop :=
  IsPushout A.ι (toUnit _) p X.hom

/-- The product with a simplicial set on the right keeps pushouts. -/
theorem tensorRight_isPushout {P Q R S : SSet.{u}} {f : P ⟶ Q} {g : P ⟶ R} {h : Q ⟶ S} {i : R ⟶ S}
    (sq : IsPushout f g h i) (T : SSet.{u}) : IsPushout (f ▷ T) (g ▷ T) (h ▷ T) (i ▷ T) :=
  (sq.map (tensorLeft T)).of_iso (β_ _ _) (β_ _ _) (β_ _ _) (β_ _ _)
    (BraidedCategory.braiding_naturality_right _ _) (BraidedCategory.braiding_naturality_right _ _)
    (BraidedCategory.braiding_naturality_right _ _) (BraidedCategory.braiding_naturality_right _ _)

/-- The product with a simplicial set on the left keeps pushouts. -/
theorem tensorLeft_isPushout {P Q R S : SSet.{u}} {f : P ⟶ Q} {g : P ⟶ R} {h : Q ⟶ S} {i : R ⟶ S}
    (sq : IsPushout f g h i) (T : SSet.{u}) : IsPushout (T ◁ f) (T ◁ g) (T ◁ h) (T ◁ i) :=
  sq.map (tensorLeft T)

/-- A map out of the product with a quotient is constant if it is so before the quotient and over
the base point. -/
theorem eq_const_of_isQuotient (hp : IsQuotient A p) {M Z : SSet.{u}} {g : X.right ⊗ M ⟶ Z}
    {z : 𝟙_ SSet.{u} ⟶ Z} (h₁ : (p ▷ M) ≫ g = toUnit _ ≫ z)
    (h₂ : (X.hom ▷ M) ≫ g = toUnit _ ≫ z) : g = toUnit _ ≫ z :=
  (tensorRight_isPushout hp M).hom_ext (by rw [h₁, comp_toUnit_assoc])
    (by rw [h₂, comp_toUnit_assoc])

/-- The projection of the product of two pointed simplicial sets to their smash product. -/
noncomputable def toSmash (X Y : PointedSSet.{u}) :
    X.right ⊗ Y.right ⟶ (PointedSSet.smash.obj (X, Y)).right :=
  pushout.inl (PointedSSet.wedgeInclusion X Y) (toUnit _)

/-- The smash product collapses the wedge of the two factors. -/
theorem wedgeInclusion_toSmash (X Y : PointedSSet.{u}) : PointedSSet.wedgeInclusion X Y ≫
    toSmash X Y = toUnit _ ≫ (PointedSSet.smash.obj (X, Y)).hom :=
  pushout.condition

/-- The smash product collapses the first factor. -/
@[reassoc]
theorem whiskerLeft_toSmash (X Y : PointedSSet.{u}) :
    (X.right ◁ Y.hom) ≫ toSmash X Y = toUnit _ ≫ (PointedSSet.smash.obj (X, Y)).hom := by
  have e : X.right ◁ Y.hom = (ρ_ X.right).hom ≫ coprod.inl ≫ PointedSSet.wedgeInclusion X Y := by
    rw [PointedSSet.wedgeInclusion, coprod.inl_desc]
    ext1
    · simp [rightUnitor_hom]
    · simp [toUnit_unique (snd X.right (𝟙_ SSet)) (toUnit _)]
  rw [e, Category.assoc, Category.assoc, wedgeInclusion_toSmash, comp_toUnit_assoc,
    comp_toUnit_assoc]

/-- The smash product collapses the second factor. -/
@[reassoc]
theorem whiskerRight_toSmash (X Y : PointedSSet.{u}) :
    (X.hom ▷ Y.right) ≫ toSmash X Y = toUnit _ ≫ (PointedSSet.smash.obj (X, Y)).hom := by
  have e : X.hom ▷ Y.right = (λ_ Y.right).hom ≫ coprod.inr ≫ PointedSSet.wedgeInclusion X Y := by
    rw [PointedSSet.wedgeInclusion, coprod.inr_desc]
    ext1
    · simp [toUnit_unique (fst (𝟙_ SSet) Y.right) (toUnit _)]
    · simp [leftUnitor_hom]
  rw [e, Category.assoc, Category.assoc, wedgeInclusion_toSmash, comp_toUnit_assoc,
    comp_toUnit_assoc]

/-- The map out of the smash product that a map out of the product defines if it collapses both
factors. -/
theorem existsUnique_smash {Z : SSet.{u}} {h : X.right ⊗ Y.right ⟶ Z} {z : 𝟙_ SSet.{u} ⟶ Z}
    (h₁ : (X.right ◁ Y.hom) ≫ h = toUnit _ ≫ z) (h₂ : (X.hom ▷ Y.right) ≫ h = toUnit _ ≫ z) :
    ∃! g : (PointedSSet.smash.obj (X, Y)).right ⟶ Z,
      toSmash X Y ≫ g = h ∧ (PointedSSet.smash.obj (X, Y)).hom ≫ g = z := by
  have w : PointedSSet.wedgeInclusion X Y ≫ h = toUnit _ ≫ z := by
    apply coprod.hom_ext
    · have e : lift (𝟙 _) (toUnit _ ≫ Y.hom) = (ρ_ X.right).inv ≫ X.right ◁ Y.hom := by
        ext1 <;> simp
      rw [PointedSSet.wedgeInclusion, coprod.inl_desc_assoc, e, Category.assoc, h₁,
        comp_toUnit_assoc, comp_toUnit_assoc]
    · have e : lift (toUnit _ ≫ X.hom) (𝟙 _) = (λ_ Y.right).inv ≫ X.hom ▷ Y.right := by
        ext1 <;> simp
      rw [PointedSSet.wedgeInclusion, coprod.inr_desc_assoc, e, Category.assoc, h₂,
        comp_toUnit_assoc, comp_toUnit_assoc]
  exact ⟨pushout.desc h z w, ⟨pushout.inl_desc _ _ _, pushout.inr_desc _ _ _⟩, fun g hg =>
    pushout.hom_ext (hg.1.trans (pushout.inl_desc _ _ _).symm)
      (hg.2.trans (pushout.inr_desc _ _ _).symm)⟩

/-- A square that collapses a subcomplex is a pushout if maps that collapse it factor uniquely. -/
theorem isQuotient_of_existsUnique (w : A.ι ≫ p = toUnit _ ≫ X.hom)
    (h : ∀ (Z : SSet.{u}) (f : K ⟶ Z) (z : 𝟙_ SSet.{u} ⟶ Z), A.ι ≫ f = toUnit _ ≫ z →
      ∃! g : X.right ⟶ Z, p ≫ g = f ∧ X.hom ≫ g = z) : IsQuotient A p :=
  ⟨⟨w⟩, ⟨PushoutCocone.IsColimit.mk w (fun s => (h _ s.inl s.inr s.condition).choose)
    (fun s => (h _ s.inl s.inr s.condition).choose_spec.1.1)
    (fun s => (h _ s.inl s.inr s.condition).choose_spec.1.2)
    fun s m h₁ h₂ => (h _ s.inl s.inr s.condition).choose_spec.2 m ⟨h₁, h₂⟩⟩⟩

/-- The smash product of two quotients is the quotient of the product. -/
theorem isQuotient_smash (hp : IsQuotient A p) (hq : IsQuotient B q) :
    IsQuotient (X := PointedSSet.smash.obj (X, Y)) (A.unionProd B) ((p ⊗ₘ q) ≫ toSmash X Y) := by
  refine isQuotient_of_existsUnique ?_ fun Z f z hf => ?_
  · apply (Subcomplex.unionProd.isPushout A B).hom_ext
    · have e : (K ◁ B.ι) ≫ (p ⊗ₘ q) = (p ⊗ₘ toUnit _) ≫ (X.right ◁ Y.hom) := by
        rw [← id_tensorHom, tensorHom_comp_tensorHom, hq.w, ← id_tensorHom,
          tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
      rw [reassoc_of% Subcomplex.unionProd.ι₁_ι A B, comp_toUnit_assoc, reassoc_of% e,
        whiskerLeft_toSmash, comp_toUnit_assoc]
    · have e : (A.ι ▷ L) ≫ (p ⊗ₘ q) = (toUnit _ ⊗ₘ q) ≫ (X.hom ▷ Y.right) := by
        rw [← tensorHom_id, tensorHom_comp_tensorHom, hp.w, ← tensorHom_id,
          tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
      rw [reassoc_of% Subcomplex.unionProd.ι₂_ι A B, comp_toUnit_assoc, reassoc_of% e,
        whiskerRight_toSmash, comp_toUnit_assoc]
  · have h₁ : (K ◁ B.ι) ≫ f = toUnit _ ≫ z := by
      rw [← Subcomplex.unionProd.ι₁_ι A B, Category.assoc, hf, comp_toUnit_assoc]
    have h₂ : (A.ι ▷ L) ≫ f = toUnit _ ≫ z := by
      rw [← Subcomplex.unionProd.ι₂_ι A B, Category.assoc, hf, comp_toUnit_assoc]
    have sq := tensorRight_isPushout hp L
    obtain ⟨g, hg₁, hg₂⟩ : ∃ g : X.right ⊗ L ⟶ Z,
        (p ▷ L) ≫ g = f ∧ (X.hom ▷ L) ≫ g = toUnit _ ≫ z :=
      ⟨sq.desc f (toUnit _ ≫ z) (by rw [h₂, comp_toUnit_assoc]), sq.inl_desc _ _ _,
        sq.inr_desc _ _ _⟩
    have hg : (X.right ◁ B.ι) ≫ g = toUnit _ ≫ z := eq_const_of_isQuotient hp
      (by rw [← whisker_exchange_assoc, hg₁, h₁])
      (by rw [← whisker_exchange_assoc, hg₂, comp_toUnit_assoc])
    have sq' := tensorLeft_isPushout hq X.right
    obtain ⟨h, hh₁, hh₂⟩ : ∃ h : X.right ⊗ Y.right ⟶ Z,
        (X.right ◁ q) ≫ h = g ∧ (X.right ◁ Y.hom) ≫ h = toUnit _ ≫ z :=
      ⟨sq'.desc g (toUnit _ ≫ z) (by rw [hg, comp_toUnit_assoc]), sq'.inl_desc _ _ _,
        sq'.inr_desc _ _ _⟩
    have hh : (X.hom ▷ Y.right) ≫ h = toUnit _ ≫ z :=
      (tensorLeft_isPushout hq (𝟙_ SSet)).hom_ext
        (by rw [whisker_exchange_assoc, hh₁, hg₂, comp_toUnit_assoc])
        (by rw [whisker_exchange_assoc, hh₂, comp_toUnit_assoc, comp_toUnit_assoc])
    obtain ⟨k, ⟨hk₁, hk₂⟩, hk⟩ := existsUnique_smash hh₂ hh
    refine ⟨k, ⟨by rw [Category.assoc, hk₁, tensorHom_def, Category.assoc, hh₁, hg₁], hk₂⟩,
      fun m ⟨hm₁, hm₂⟩ => hk m ⟨?_, hm₂⟩⟩
    rw [Category.assoc, tensorHom_def, Category.assoc] at hm₁
    refine sq'.hom_ext (sq.hom_ext ?_ ?_) ?_
    · rw [hm₁, hh₁, hg₁]
    · rw [← whisker_exchange_assoc, whiskerRight_toSmash_assoc, hm₂, comp_toUnit_assoc, hh₁, hg₂]
    · rw [whiskerLeft_toSmash_assoc, hm₂, hh₂]

/-- A map is constant on a subcomplex if it is constant on its simplices. -/
theorem ι_comp_eq_iff {Z : SSet.{u}} {f : K ⟶ Z} {z : 𝟙_ SSet.{u} ⟶ Z} :
    A.ι ≫ f = toUnit _ ≫ z ↔ ∀ k, ∀ x ∈ A.obj k, f.app k x = z.app k PUnit.unit :=
  ⟨fun h k x hx => ConcreteCategory.congr_hom (NatTrans.congr_app h k) ⟨x, hx⟩,
    fun h => by ext k x; exact h k x.1 x.2⟩

/-- The simplices that a quotient sends to the base point are those of the collapsed part. -/
theorem app_eq_base_iff (hp : IsQuotient A p) {k : SimplexCategoryᵒᵖ} (x : K.obj k) :
    p.app k x = X.hom.app k PUnit.unit ↔ x ∈ A.obj k := by
  refine (Types.pushoutCocone_inl_eq_inr_iff_of_isColimit
    (hp.map ((evaluation _ _).obj k)).isColimit Subtype.val_injective x PUnit.unit).trans
      ⟨?_, fun hx => ⟨⟨x, hx⟩, rfl, rfl⟩⟩
  rintro ⟨y, rfl, -⟩
  exact y.2

/-- A simplex of a quotient comes from a simplex before it or is the base point. -/
theorem exists_app_eq_or (hp : IsQuotient A p) {k : SimplexCategoryᵒᵖ} (y : X.right.obj k) :
    (∃ x, p.app k x = y) ∨ X.hom.app k PUnit.unit = y :=
  (Types.eq_or_eq_of_isPushout (hp.map ((evaluation _ _).obj k)) y).imp_right
    fun ⟨_, h⟩ => h

/-- Quotients may be formed up to isomorphism. -/
theorem isQuotient_iso_comp {K' : SSet.{u}} {A' : K'.Subcomplex} (e : K' ≅ K)
    (he : ∀ k, ∀ x, x ∈ A'.obj k ↔ e.hom.app k x ∈ A.obj k) (hp : IsQuotient A p) :
    IsQuotient A' (e.hom ≫ p) := by
  refine isQuotient_of_existsUnique ?_ fun Z f z hf => ?_
  · rw [ι_comp_eq_iff]
    exact fun k x hx => ι_comp_eq_iff.1 hp.w k _ ((he k x).1 hx)
  · rw [ι_comp_eq_iff] at hf
    have h : A.ι ≫ e.inv ≫ f = toUnit _ ≫ z := by
      rw [ι_comp_eq_iff]
      refine fun k x hx => hf k _ ((he k _).2 ?_)
      have hx' : e.hom.app k (e.inv.app k x) = x :=
        ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id k) x
      exact hx'.symm ▸ hx
    refine ⟨hp.desc (e.inv ≫ f) z h, ⟨by rw [Category.assoc, hp.inl_desc, e.hom_inv_id_assoc],
      hp.inr_desc _ _ _⟩, fun g hg => hp.hom_ext ?_ ?_⟩
    · rw [hp.inl_desc, ← hg.1, Category.assoc, e.inv_hom_id_assoc]
    · rw [hp.inr_desc, hg.2]

/-- The simplicial cube: the `n`-fold product of the simplicial interval. -/
def cube (n : ℕ) : SSet.{u} where
  obj k := Fin n → (Δ[1] : SSet.{u}).obj k
  map θ := ↾fun x i => (Δ[1] : SSet.{u}).map θ (x i)

/-- The boundary of the simplicial cube: the simplices with a coordinate at an end. -/
def cubeBoundary (n : ℕ) : (cube.{u} n).Subcomplex where
  obj k := {x | ∃ i, x i ∈ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).obj k}
  map θ := fun _ ⟨i, hi⟩ => ⟨i, (∂Δ[1]).map θ hi⟩

/-- A cube is the product of the interval, its first coordinate, with a smaller cube. -/
def cubeSuccIso (n : ℕ) : cube.{u} (n + 1) ≅ Δ[1] ⊗ cube.{u} n where
  hom := { app k := ↾fun x => (x 0, fun i => x i.succ) }
  inv :=
    { app k := ↾fun x => Fin.cons (α := fun _ => (Δ[1] : SSet.{u}).obj k) x.1 x.2
      naturality k k' θ := by
        ext x
        funext i
        exact Fin.cases rfl (fun _ => rfl) i }
  hom_inv_id := by
    ext k x
    exact Fin.cons_self_tail (α := fun _ => (Δ[1] : SSet.{u}).obj k) x
  inv_hom_id := rfl

/-- The cube of dimension one is the interval. -/
def cubeOneIso : cube.{u} 1 ≅ Δ[1] where
  hom := { app k := ↾fun x => x 0 }
  inv := { app k := ↾fun x _ => x }
  hom_inv_id := by
    ext k x
    funext i
    exact congrArg x (Subsingleton.elim _ _)
  inv_hom_id := rfl

/-- The cube of dimension zero is a point. -/
def cubeZeroIso : cube.{u} 0 ≅ 𝟙_ SSet.{u} where
  hom := toUnit _
  inv :=
    { app k := ↾fun _ i => i.elim0
      naturality k k' θ := by
        ext x
        funext i
        exact i.elim0 }
  hom_inv_id := by
    ext k x
    funext i
    exact i.elim0
  inv_hom_id := toUnit_unique _ _

/-- The sphere of dimension zero is a point with a disjoint base point. -/
theorem isQuotient_zero : IsQuotient (X := Under.mk (coprod.inr : 𝟙_ SSet.{u} ⟶ 𝟙_ SSet ⨿ 𝟙_ SSet))
    (cubeBoundary 0) (cubeZeroIso.hom ≫ coprod.inl) := by
  refine isQuotient_of_existsUnique ?_ fun Z f z _ => ?_
  · rw [ι_comp_eq_iff]
    exact fun k x ⟨i, _⟩ => i.elim0
  · refine ⟨coprod.desc (cubeZeroIso.inv ≫ f) z, ⟨?_, coprod.inr_desc _ _⟩, fun g hg => ?_⟩
    · dsimp only [Under.mk_right]
      rw [Category.assoc, coprod.inl_desc, cubeZeroIso.hom_inv_id_assoc]
    · refine coprod.hom_ext ?_ ((hg.2).trans (coprod.inr_desc _ _).symm)
      rw [coprod.inl_desc, ← hg.1]
      dsimp only [Under.mk_right]
      rw [Category.assoc, cubeZeroIso.inv_hom_id_assoc]

/-- The simplicial sphere is the simplicial cube with its boundary collapsed to the base point. -/
theorem exists_isQuotient_sphere (n : ℕ) :
    ∃ p : cube.{u} n ⟶ (PointedSSet.sphere n).right,
      IsQuotient (X := PointedSSet.sphere n) (cubeBoundary n) p := by
  induction n with
  | zero => exact ⟨_, isQuotient_zero⟩
  | succ n ih =>
    obtain ⟨q, hq⟩ := ih
    match n with
    | 0 =>
      refine ⟨_, isQuotient_iso_comp cubeOneIso (fun k x => ⟨?_, fun h => ⟨0, h⟩⟩)
        (IsPushout.of_hasPushout _ _)⟩
      rintro ⟨i, hi⟩
      rwa [Fin.fin_one_eq_zero i] at hi
    | n + 1 =>
      refine ⟨_, isQuotient_iso_comp (cubeSuccIso (n + 1)) (fun k x => ?_)
        (isQuotient_smash (X := PointedSSet.circle.{u}) (IsPushout.of_hasPushout _ _) hq)⟩
      exact (Fin.exists_fin_succ.trans or_comm).trans
        (Subcomplex.mem_unionProd_iff ∂Δ[1] (cubeBoundary (n + 1))
          ((cubeSuccIso (n + 1)).hom.app k x)).symm

/-- Two pointed simplicial sets that collapse the same subcomplex are isomorphic. -/
theorem nonempty_iso_of_isQuotient {p' : K ⟶ Y.right} (hp : IsQuotient A p)
    (hp' : IsQuotient A p') : Nonempty (X ≅ Y) :=
  ⟨Under.isoMk (hp.isoIsPushout _ _ hp') (hp.inr_isoIsPushout_hom _ _ hp')⟩

/-- The part of a cylinder that the smash product with the circle collapses. -/
theorem circleCollapse_comp_eq_iff {k : 𝟙_ SSet.{u} ⟶ K} {Z : SSet.{u}} {f : K ⊗ Δ[1] ⟶ Z}
    {z : 𝟙_ SSet.{u} ⟶ Z} : SSet.circleCollapse K k ≫ f = toUnit _ ≫ z ↔
      ((Subcomplex.range k).unionProd ∂Δ[1]).ι ≫ f = toUnit _ ≫ z := by
  constructor
  · intro h
    rw [ι_comp_eq_iff]
    rintro i ⟨a, t⟩ (⟨-, ht⟩ | ⟨⟨y, hy⟩, -⟩)
    · have h₁ : (K ◁ (∂Δ[1]).ι) ≫ f = toUnit _ ≫ z := by
        rw [← comp_toUnit_assoc coprod.inl, ← h, SSet.circleCollapse, coprod.inl_desc_assoc]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ i)
        (show (K ⊗ (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).toSSet).obj i from (a, ⟨t, ht⟩))
    · have h₂ : (k ▷ Δ[1]) ≫ f = toUnit _ ≫ z := by
        rw [← comp_toUnit_assoc coprod.inr, ← h, SSet.circleCollapse, coprod.inr_desc_assoc]
      obtain rfl : k.app i y = a := hy
      exact ConcreteCategory.congr_hom (NatTrans.congr_app h₂ i)
        (show (𝟙_ SSet.{u} ⊗ Δ[1]).obj i from (y, t))
  · intro h
    rw [ι_comp_eq_iff] at h
    apply coprod.hom_ext
    · rw [SSet.circleCollapse, coprod.inl_desc_assoc, comp_toUnit_assoc]
      ext i x
      exact h i _ (Or.inl ⟨trivial, x.2.2⟩)
    · rw [SSet.circleCollapse, coprod.inr_desc_assoc, comp_toUnit_assoc]
      ext i x
      exact h i _ (Or.inr ⟨⟨x.1, rfl⟩, trivial⟩)

/-- The circle is the interval with its ends collapsed to the base point. -/
theorem isQuotient_circle : IsQuotient (X := PointedSSet.circle) (SSet.boundary.{u} 1)
    (pushout.inl (SSet.boundary.{u} 1).ι (toUnit _)) :=
  IsPushout.of_hasPushout _ _

/-- A pointed simplicial set is the quotient of itself that collapses the base point. -/
theorem isQuotient_id (X : PointedSSet.{u}) : IsQuotient (Subcomplex.range X.hom) (𝟙 X.right) := by
  refine isQuotient_of_existsUnique ?_ fun Z f z hf => ⟨f, ⟨Category.id_comp f, ?_⟩, fun g hg =>
    (Category.id_comp g).symm.trans hg.1⟩
  · rw [ι_comp_eq_iff]
    rintro k _ ⟨y, rfl⟩
    rfl
  · ext k y
    exact ι_comp_eq_iff.1 hf k _ ⟨y, rfl⟩

/-- The smash product with the circle that is formed from the interval is the smash product. -/
theorem nonempty_smashCircle_iso (X : PointedSSet.{u}) :
    Nonempty (SSet.smashCircle.obj X ≅ PointedSSet.smash.obj (PointedSSet.circle, X)) := by
  have h := isQuotient_iso_comp (A' := (Subcomplex.range X.hom).unionProd ∂Δ[1])
    (A := (∂Δ[1]).unionProd (Subcomplex.range X.hom)) (β_ X.right Δ[1]) (fun k x =>
      ⟨fun h => h.elim (fun h => Or.inr ⟨h.2, trivial⟩) fun h => Or.inl ⟨trivial, h.1⟩,
        fun h => h.elim (fun h => Or.inr ⟨h.2, trivial⟩) fun h => Or.inl ⟨trivial, h.1⟩⟩)
    (isQuotient_smash isQuotient_circle (isQuotient_id X))
  refine nonempty_iso_of_isQuotient
    (p := pushout.inl (SSet.circleCollapse X.right X.hom) (toUnit _)) ?_ h
  exact isQuotient_of_existsUnique (circleCollapse_comp_eq_iff.1 pushout.condition)
    fun Z f z hf => ⟨pushout.desc f z (circleCollapse_comp_eq_iff.2 hf),
      ⟨pushout.inl_desc _ _ _, pushout.inr_desc _ _ _⟩, fun g hg =>
        pushout.hom_ext (hg.1.trans (pushout.inl_desc _ _ _).symm)
          (hg.2.trans (pushout.inr_desc _ _ _).symm)⟩

/-- The smash product of the circle and a sphere is the next sphere. -/
theorem nonempty_smash_sphere_iso (n : ℕ) :
    Nonempty (PointedSSet.smash.obj (PointedSSet.circle, PointedSSet.sphere.{u} n) ≅
      PointedSSet.sphere (n + 1)) :=
  match n with
  | 0 => nonempty_iso_of_isQuotient (isQuotient_smash isQuotient_circle.{u} isQuotient_zero)
      (isQuotient_iso_comp (whiskerLeftIso Δ[1] cubeZeroIso.{u} ≪≫ ρ_ _) (fun _ _ =>
        ⟨fun h => h.elim (fun h => h.2.choose.elim0) And.left, fun h => Or.inr ⟨h, trivial⟩⟩)
        isQuotient_circle)
  | _ + 1 => ⟨Iso.refl _⟩

/-- Quotients are determined up to isomorphism. -/
theorem isQuotient_comp_iso (hp : IsQuotient A p) (e : X ≅ Y) : IsQuotient A (p ≫ e.hom.right) :=
  hp.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) ((Under.forget _).mapIso e) (by simp) (by simp)
    (by simp) (by simp)

/-- The iterated suspension of a pointed simplicial set is the product with a cube, with the
boundary of the cube and the base point collapsed. -/
theorem exists_isQuotient_smashSphere (X : PointedSSet.{u}) (n : ℕ) :
    ∃ p : cube.{u} n ⊗ X.right ⟶ ((SSet.smashSphere n).obj X).right,
      IsQuotient (X := (SSet.smashSphere n).obj X)
        ((cubeBoundary n).unionProd (Subcomplex.range X.hom)) p := by
  induction n with
  | zero =>
    exact ⟨_, isQuotient_iso_comp (whiskerRightIso cubeZeroIso X.right ≪≫ λ_ X.right) (fun _ _ =>
      ⟨fun h => h.elim And.right fun h => h.1.choose.elim0, fun h => Or.inl ⟨trivial, h⟩⟩)
      (isQuotient_id X)⟩
  | succ n ih =>
    obtain ⟨q, hq⟩ := ih
    obtain ⟨e⟩ := nonempty_smashCircle_iso ((SSet.smashSphere n).obj X)
    refine ⟨_, isQuotient_comp_iso (isQuotient_iso_comp
      (whiskerRightIso (cubeSuccIso n) X.right ≪≫ α_ _ _ _) (fun k x => ?_)
      (isQuotient_smash isQuotient_circle hq)) e.symm⟩
    refine (Subcomplex.mem_unionProd_iff _ _ x).trans (Iff.trans ?_
      (Subcomplex.mem_unionProd_iff (SSet.boundary.{u} 1)
        ((cubeBoundary n).unionProd (Subcomplex.range X.hom)) (x.1 0, (Fin.tail x.1, x.2))).symm)
    refine Iff.trans ?_ (or_congr_left (Subcomplex.mem_unionProd_iff (cubeBoundary n)
      (Subcomplex.range X.hom) (Fin.tail x.1, x.2)).symm)
    exact (or_congr_right (Fin.exists_fin_succ.trans or_comm)).trans or_assoc.symm

/-- The iterated suspensions of a pointed simplicial set are its smash products with spheres. -/
theorem nonempty_smashSphere_iso (X : PointedSSet.{u}) (n : ℕ) :
    Nonempty ((SSet.smashSphere n).obj X ≅ PointedSSet.smash.obj (PointedSSet.sphere n, X)) := by
  obtain ⟨p, hp⟩ := exists_isQuotient_smashSphere X n
  obtain ⟨q, hq⟩ := exists_isQuotient_sphere.{u} n
  exact nonempty_iso_of_isQuotient hp (isQuotient_smash hq (isQuotient_id X))

/-- The sphere of dimension zero is the unit of the smash product. -/
theorem nonempty_smash_zero_iso (X : PointedSSet.{u}) :
    Nonempty (PointedSSet.smash.obj (X, PointedSSet.sphere 0) ≅ X) :=
  nonempty_iso_of_isQuotient (isQuotient_smash (isQuotient_id X) isQuotient_zero)
    (isQuotient_iso_comp (whiskerLeftIso X.right cubeZeroIso ≪≫ ρ_ X.right) (fun _ _ =>
      ⟨fun h => h.elim (fun h => h.2.choose.elim0) And.left, fun h => Or.inr ⟨h, trivial⟩⟩)
      (isQuotient_id X))

end Published2.SimplicialSphere
