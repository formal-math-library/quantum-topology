import Canon.Lemmas.InfinityCat.Proofs.ModuleColimits.CutsUnder
import Canon.Lemmas.InfinityCat.Proofs.ModuleColimits.Wedge

/-!
# The bar construction is cofinal below a semi-inert map out of its apex

Let `ω` be a cone of pointed sets on the simplex category whose members are the cuts of ordinals
and whose apex is a point.  The semi-inert maps out of the members of `ω` that lie over a semi-inert
map out of the apex have the wedges of the members with a pointed set as a cofinal diagram, or the
null maps if the map out of the apex is null.

## Main definitions and results

* `InfinityCat.KanExtension.toBelow`
* `InfinityCat.SemiInertAlong.isCofinal_toBelow_nulls`
* `InfinityCat.SemiInertAlong.isCofinal_toBelow_wedges`
-/

universe u v

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

namespace FinPtd

variable {a b p r U : FinPtd.{u}}

/-- **Lifts to a wedge.**  Let `s` be semi-inert and `t` a map to the wedge of a point `p` and `r`.
A lift of `t` to the wedge of a pointed set `b` over `p` and `r` that extends a given map on `s` is
given by the images in `b` of the points over `p` that are not hit by `s`. -/
theorem existsUnique_wedgeLift {s : a ⟶ U} (hs : IsSemiInert s) {φ : a ⟶ b} {ε : b ⟶ p}
    (hε : ∀ i, ε i ≠ none) (hφ : ∀ i, φ i ≠ none) [Subsingleton (Fin p.card)] {t : U ⟶ wedge p r}
    (hst : s ≫ t = φ ≫ ε ≫ inl p r)
    (c : {z : Fin U.card // (∃ i, t z = inl p r i) ∧ ∀ i, s i ≠ some z} → Fin b.card) :
    ∃! ψ : U ⟶ wedge b r, s ≫ ψ = φ ≫ inl b r ∧ ψ ≫ wedgeMap ε r = t ∧
      ∀ z, ψ z.1 = inl b r (c z) := by
  have hinl : ∀ i : Fin b.card, ∃ k, ε i = some k ∧
      wedgeMap ε r (Fin.castAdd r.card i) = inl p r k := fun i ↦ by
    obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 (hε i)
    refine ⟨k, hk, (congrFun (inl_desc (ε ≫ inl p r) (inr p r)) i).trans ?_⟩
    exact congrArg (Option.bind · (inl p r)) hk
  have hinr : ∀ i : Fin r.card, wedgeMap ε r (Fin.natAdd b.card i) = inr p r i :=
    fun i ↦ congrFun (inr_desc (ε ≫ inl p r) (inr p r)) i
  have hne : ∀ (i : Fin p.card) (j : Fin r.card), inl p r i ≠ inr p r j := fun i j h ↦ by
    have := congrArg Fin.val (Option.some.inj h)
    simp only [Fin.val_castAdd, Fin.val_natAdd] at this
    omega
  have hs' : ∀ i, ∃ z j k, s i = some z ∧ φ i = some j ∧ ε j = some k ∧ t z = inl p r k := by
    intro i
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.1 (hφ i)
    obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 (hε j)
    have h : (s i).bind t = inl p r k := (congrFun hst i).trans (by
      change (φ i).bind (fun j ↦ (ε j).bind (inl p r)) = _
      rw [hj, Option.bind_some, hk, Option.bind_some])
    obtain ⟨z, hz, hz'⟩ := Option.bind_eq_some_iff.1 h
    exact ⟨z, j, k, hz, hj, hk, hz'⟩
  have key : ∀ z : Fin U.card, ∃! o : Option (Fin (wedge b r).card),
      (∀ i, s i = some z → o = (φ i).bind (inl b r)) ∧ o.bind (wedgeMap ε r) = t z ∧
        ∀ h, o = inl b r (c ⟨z, h⟩) := by
    intro z
    by_cases hz : ∃ i, s i = some z
    · obtain ⟨i, hi⟩ := hz
      obtain ⟨z', j, k, h₁, h₂, h₃, h₄⟩ := hs' i
      obtain rfl : z = z' := Option.some.inj (hi.symm.trans h₁)
      refine ⟨inl b r j, ⟨fun i' hi' ↦ ?_, ?_, fun h ↦ absurd hi (h.2 i)⟩, fun o ho ↦ ?_⟩
      · obtain rfl : i' = i := hs i' i (hi'.trans hi.symm) (by simp [hi'])
        rw [h₂, Option.bind_some]
      · obtain ⟨k', hk', h⟩ := hinl j
        exact h.trans ((congrArg (inl p r) (Option.some.inj (hk'.symm.trans h₃))).trans h₄.symm)
      · rw [ho.1 i hi, h₂, Option.bind_some]
    obtain h₀ | ⟨w, hw⟩ := Option.eq_none_or_eq_some (t z)
    · refine ⟨none, ⟨fun i hi ↦ absurd ⟨i, hi⟩ hz, h₀.symm, fun h ↦ ?_⟩, fun o ho ↦ ?_⟩
      · obtain ⟨j, hj⟩ := h.1
        exact absurd (h₀.symm.trans hj) (by simp [inl])
      · rcases o with _ | o
        · rfl
        · have h : wedgeMap ε r o = none := ho.2.1.trans h₀
          induction o using Fin.addCases with
          | left i =>
            obtain ⟨k, -, hk⟩ := hinl i
            exact absurd (hk.symm.trans h) (by simp [inl])
          | right i => exact absurd ((hinr i).symm.trans h) (by simp [inr])
    · induction w using Fin.addCases with
      | left k =>
        have hz' : (∃ i, t z = inl p r i) ∧ ∀ i, s i ≠ some z := ⟨⟨k, hw⟩, fun i hi ↦ hz ⟨i, hi⟩⟩
        refine ⟨inl b r (c ⟨z, hz'⟩), ⟨fun i hi ↦ absurd ⟨i, hi⟩ hz, ?_, fun _ ↦ rfl⟩,
          fun o ho ↦ ho.2.2 hz'⟩
        obtain ⟨k', -, h⟩ := hinl (c ⟨z, hz'⟩)
        exact h.trans ((congrArg (inl p r) (Subsingleton.elim k' k)).trans hw.symm)
      | right j =>
        refine ⟨inr b r j, ⟨fun i hi ↦ absurd ⟨i, hi⟩ hz, (hinr j).trans hw.symm, fun h ↦ ?_⟩,
          fun o ho ↦ ?_⟩
        · obtain ⟨i, hi⟩ := h.1
          exact absurd (hi.symm.trans hw) (hne i j)
        · have h : o.bind (wedgeMap ε r) = inr p r j := ho.2.1.trans hw
          obtain ⟨o', rfl, ho'⟩ := Option.bind_eq_some_iff.1 h
          induction o' using Fin.addCases with
          | left i =>
            obtain ⟨k, -, hk⟩ := hinl i
            exact absurd (hk.symm.trans ho') (hne k j)
          | right i =>
            obtain rfl : i = j :=
              Fin.natAdd_injective _ _ (Option.some.inj ((hinr i).symm.trans ho'))
            rfl
  choose ψ hψ hu using key
  refine ⟨ψ, ⟨?_, ?_, ?_⟩, fun ψ' h' ↦ funext fun z ↦ hu z _ ⟨?_, ?_, ?_⟩⟩
  · funext i
    obtain ⟨z, j, k, h₁, -⟩ := hs' i
    exact (congrArg (Option.bind · ψ) h₁).trans ((hψ z).1 i h₁)
  · exact funext fun z ↦ (hψ z).2.1
  · exact fun z ↦ (hψ z.1).2.2 z.2
  · intro i hi
    exact (congrArg (Option.bind · ψ') hi).symm.trans (congrFun h'.1 i)
  · exact congrFun h'.2.1 z
  · exact fun h ↦ h'.2.2 ⟨z, h⟩

/-- A point over the first summand comes from it. -/
theorem exists_eq_inl {ε : b ⟶ p} {ψ : U ⟶ wedge b r} {z : Fin U.card} {i : Fin p.card}
    (h : (ψ ≫ wedgeMap ε r) z = inl p r i) : ∃ j, ψ z = inl b r j := by
  obtain ⟨w, hw, h⟩ := Option.bind_eq_some_iff.1 h
  induction w using Fin.addCases with
  | left j => exact ⟨j, hw⟩
  | right j =>
    have h := congrArg Fin.val (Option.some.inj
      ((congrFun (inr_desc (ε ≫ inl p r) (inr p r)) j).symm.trans h))
    simp only [Fin.val_castAdd, Fin.val_natAdd] at h
    omega

end FinPtd

/-! ### Small sets of objects -/

/-- The objects of the simplex category form a small set. -/
instance small_deltaN (n : ℕ) : Small.{0} (DeltaN.{u} n) :=
  inferInstanceAs (Small.{0} (ULift.{u} (Fin n → SimplexCategory)))

/-- A join of small categories has a small set of objects. -/
instance small_join {K : Type u} {L : Type v} [Category.{0} K] [Category.{0} L] [Small.{0} K]
    [Small.{0} L] : Small.{0} (Join K L) :=
  small_of_injective (β := K ⊕ L)
    (f := fun x ↦ Join.rec (motive := fun _ ↦ K ⊕ L) Sum.inl Sum.inr x) (by
      rintro (x | x) (y | y) h <;> cases h <;> rfl)

/-- The semi-inert maps out of the values of a functor form a small set. -/
instance SemiInertAlong.small {J : Type u} [Category.{0} J] [Small.{0} J] (γ : J ⥤ FinPtd.{u}) :
    Small.{0} (SemiInertAlong γ) :=
  small_of_injective (β := Σ x : J, Σ t : ℕ, (Fin (γ.obj x).card → Option (Fin t)))
    (f := fun a ↦ ⟨a.obj.left, a.obj.right.card, a.obj.hom⟩) (by
      rintro ⟨⟨x, ⟨t⟩, s⟩, _⟩ ⟨⟨x', ⟨t'⟩, s'⟩, _⟩ h
      obtain ⟨rfl, h⟩ := Sigma.mk.inj h
      obtain ⟨rfl, h⟩ := Sigma.mk.inj (eq_of_heq h)
      obtain rfl := eq_of_heq h
      rfl)

namespace KanExtension

variable {K L : Type u} [Category.{0} K] [Category.{0} L] {P : L → Prop}

/-- The objects of a class below an object form a small set. -/
instance small_below [Small.{0} L] (b : L) : Small.{0} (Below P b) :=
  small_of_injective (β := Σ x : L, (x ⟶ b)) (f := fun a ↦ ⟨a.left.obj, a.hom⟩) (by
    rintro ⟨⟨x, _⟩, ⟨⟨⟩⟩, f⟩ ⟨⟨x', _⟩, ⟨⟨⟩⟩, f'⟩ h
    obtain rfl : x = x' := congrArg Sigma.fst h
    obtain rfl : f = f' := eq_of_heq (Sigma.mk.inj h).2
    rfl)

variable (Ψ : Join K (Fin 1) ⥤ L) (hΨ : ∀ x, P (Ψ.obj (.left x))) {b : L}

/-- The diagram of a cone, below an object with an arrow from the apex. -/
def toBelow (e : Ψ.obj (.right 0) ⟶ b) : K ⥤ Below P b where
  obj x := CostructuredArrow.mk (S := ObjectProperty.ι P)
    (Y := (⟨Ψ.obj (.left x), hΨ x⟩ : ObjectProperty.FullSubcategory P))
    (Ψ.map (Join.edge x 0) ≫ e)
  map f := CostructuredArrow.homMk
    (ObjectProperty.homMk (Ψ.map ((Join.inclLeft K (Fin 1)).map f)))
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ e) (Ψ.map_comp _ _).symm))
  map_id x := CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _
    ((congrArg Ψ.map ((Join.inclLeft K (Fin 1)).map_id x)).trans (Ψ.map_id _)))
  map_comp f g := CostructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _
    ((congrArg Ψ.map ((Join.inclLeft K (Fin 1)).map_comp f g)).trans (Ψ.map_comp _ _)))

/-- The cone at an object isomorphic to the apex maps to the given one. -/
def toBelowCone (e : Ψ.obj (.right 0) ≅ b) :
    Join.mapPair (toBelow Ψ hΨ e.hom) (𝟭 (Fin 1)) ⋙ cone P (ComposableArrows.mk₀ b) ⟶ Ψ where
  app x := match x with
    | .left x => 𝟙 (Ψ.obj (.left x))
    | .right 0 => e.inv
  naturality {x y} f := by
    cases f with
    | left x y f => exact (Category.comp_id _).trans (Category.id_comp _).symm
    | right i j f =>
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      have hf : Ψ.map ((Join.inclRight K (Fin 1)).map f) = 𝟙 _ :=
        (congrArg (fun g ↦ Ψ.map ((Join.inclRight K (Fin 1)).map g))
          (Subsingleton.elim f (𝟙 _))).trans (Ψ.map_id _)
      exact (Category.id_comp _).trans ((Category.comp_id _).symm.trans
        (congrArg (e.inv ≫ ·) hf.symm))
    | edge x j =>
      obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
      change ((Ψ.map (Join.edge x 0) ≫ e.hom) ≫ 𝟙 b) ≫ e.inv = 𝟙 _ ≫ Ψ.map (Join.edge x 0)
      simp

/-- **The criterion of cuts below an object isomorphic to the apex of a cone.** -/
theorem isCofinal_toBelow_of_cuts [Small.{0} L] (Ψ : Join (DeltaN.{u} 1)ᵒᵖ (Fin 1) ⥤ L)
    (hΨ : ∀ x, P (Ψ.obj (.left x))) (e : Ψ.obj (.right 0) ≅ b)
    (h : ∀ a, P a → ∀ t : a ⟶ Ψ.obj (.right 0), ∃ (k : SimplexCategory) (S : Type) (_ : Finite S)
      (E : ∀ X : (DeltaN.{u} 1)ᵒᵖ, {f : a ⟶ Ψ.obj (.left X) // f ≫ Ψ.map (Join.edge X 0) = t} ≃
        (X.unop.shape 0 ⟶ k) × (S → Fin ((X.unop.shape 0).len + 2))),
      ∀ {X Y : (DeltaN.{u} 1)ᵒᵖ} (g : X ⟶ Y) (f : {f // f ≫ Ψ.map (Join.edge X 0) = t}) hf,
        E Y ⟨f.1 ≫ Ψ.map ((Join.inclLeft _ _).map g), hf⟩ = (g.unop 0 ≫ (E X f).1,
          fun p ↦ SimplexCategory.II.map' (g.unop 0).toOrderHom ((E X f).2 p))) :
    IsCofinal (nerveMap (toBelow Ψ hΨ e.hom)) := by
  refine isCofinal_nerveMap_of_cutsUnder _ fun a ↦ ?_
  obtain ⟨k, S, hS, E, hE⟩ := h a.left.obj a.left.property (a.hom ≫ e.inv)
  let F (X : (DeltaN.{u} 1)ᵒᵖ) : (a ⟶ (toBelow Ψ hΨ e.hom).obj X) ≃
      {f : a.left.obj ⟶ Ψ.obj (.left X) // f ≫ Ψ.map (Join.edge X 0) = a.hom ≫ e.inv} :=
    { toFun := fun f ↦ ⟨f.left.hom, (Iso.eq_comp_inv e).2
        ((Category.assoc _ _ _).trans (CostructuredArrow.w f))⟩
      invFun := fun f ↦ CostructuredArrow.homMk (ObjectProperty.homMk f.1)
        ((Category.assoc _ _ _).symm.trans ((Iso.eq_comp_inv e).1 f.2))
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact ⟨k, S, hS, fun X ↦ (F X).trans (E X), fun {X Y} g f ↦ hE g (F X f)
    (F Y (f ≫ (toBelow Ψ hΨ e.hom).map g)).2⟩

end KanExtension

namespace SemiInertAlong

open KanExtension FinPtd commutativeModulesOver

variable {ω : Join (DeltaN.{u} 1)ᵒᵖ (Fin 1) ⥤ FinPtd.{u}}

/-- Arrows between objects of the index category in its cone. -/
def leftHomEquiv (X₀ X : (DeltaN.{u} 1)ᵒᵖ) :
    ((Join.left X₀ : Join (DeltaN.{u} 1)ᵒᵖ (Fin 1)) ⟶ Join.left X) ≃
      (X.unop.shape 0 ⟶ X₀.unop.shape 0) where
  toFun f := f.down.unop 0
  invFun f := (Join.inclLeft _ _).map (Quiver.Hom.op fun i ↦ match i with | 0 => f)
  left_inv f := congrArg (fun g : X.unop ⟶ X₀.unop ↦ (Join.inclLeft _ (Fin 1)).map g.op)
    (show (fun i ↦ match i with | 0 => f.down.unop 0) = f.down.unop from
      funext fun i ↦ by obtain rfl := Subsingleton.elim i 0; rfl)
  right_inv _ := rfl

/-- **The null maps are cofinal below a null map.** -/
theorem isCofinal_toBelow_nulls {T : FinPtd.{u}} {b : SemiInertAlong ω}
    (e : (nulls ω T).obj (.right 0) ≅ b) :
    IsCofinal (nerveMap (toBelow (P := isBaseMap) (nulls ω T) (fun x ↦ ⟨x, rfl⟩) e.hom)) := by
  refine isCofinal_toBelow_of_cuts _ _ e fun a ha t ↦ ?_
  obtain ⟨⟨x, U, s⟩, hs⟩ := a
  obtain ⟨X₀, hx⟩ := ha
  change x = Join.left X₀ at hx
  subst hx
  refine ⟨X₀.unop.shape 0, Empty, inferInstance, fun X ↦
    { toFun := fun f ↦ (leftHomEquiv X₀ X f.1.hom.left, Empty.rec)
      invFun := fun f ↦ ⟨ObjectProperty.homMk
        { left := (leftHomEquiv X₀ X).symm f.1
          right := t.hom.right
          w := (comp_null _).trans ((comp_null _).symm.trans t.hom.w) }, ObjectProperty.hom_ext _
            (CommaMorphism.ext (Subsingleton.elim
              (α := (Join.left X₀ : Join (DeltaN.{u} 1)ᵒᵖ (Fin 1)) ⟶ Join.right 0) _ _)
                (Category.comp_id _))⟩
      left_inv := fun f ↦ Subtype.ext (ObjectProperty.hom_ext _ (CommaMorphism.ext
        ((leftHomEquiv X₀ X).symm_apply_apply _)
        ((congrArg (fun φ ↦ φ.hom.right) f.2).symm.trans (Category.comp_id _))))
      right_inv := fun f ↦ Prod.ext ((leftHomEquiv X₀ X).apply_symm_apply _)
        (Subsingleton.elim _ _) }, fun g f hf ↦ Prod.ext rfl (Subsingleton.elim _ _)⟩

/-- **The wedges with a pointed set are cofinal below a semi-inert map that is not null.** -/
theorem isCofinal_toBelow_wedges
    (num : ∀ X : (DeltaN.{u} 1)ᵒᵖ, Fin ((X.unop.shape 0).len + 2) ≃ Fin (ω.obj (.left X)).card)
    (hnum : ∀ {X Y : (DeltaN.{u} 1)ᵒᵖ} (f : X ⟶ Y) i, ω.map ((Join.inclLeft _ _).map f) (num X i) =
      some (num Y (SimplexCategory.II.map' (f.unop 0).toOrderHom i)))
    (hedge : ∀ X i, ω.map (Join.edge X 0) i ≠ none)
    (hpt : Subsingleton (Fin (ω.obj (.right 0)).card)) {r : FinPtd.{u}} {b : SemiInertAlong ω}
    (e : (wedges ω r).obj (.right 0) ≅ b) :
    IsCofinal (nerveMap (toBelow (P := isBaseMap) (wedges ω r) (fun x ↦ ⟨x, rfl⟩) e.hom)) := by
  refine isCofinal_toBelow_of_cuts _ _ e fun a ha t ↦ ?_
  obtain ⟨⟨x, U, s⟩, hs⟩ := a
  obtain ⟨X₀, hx⟩ := ha
  change x = Join.left X₀ at hx
  subst hx
  let S := {z : Fin U.card // (∃ i, t.hom.right z = inl (ω.obj (.right 0)) r i) ∧ ∀ i, s i ≠ some z}
  have key : ∀ (X : (DeltaN.{u} 1)ᵒᵖ)
      (g : (X.unop.shape 0 ⟶ X₀.unop.shape 0) × (S → Fin ((X.unop.shape 0).len + 2))),
      ∃! f : {f // f ≫ (wedges ω r).map (Join.edge X 0) = t},
        leftHomEquiv X₀ X f.1.hom.left = g.1 ∧
          ∀ z, f.1.hom.right z.1 = inl (ω.obj (.left X)) r (num X (g.2 z)) := by
    rintro X ⟨g, c⟩
    have hε : ω.map ((leftHomEquiv X₀ X).symm g) ≫ ω.map (Join.edge X 0) =
        ω.map (Join.edge X₀ 0) :=
      (ω.map_comp _ _).symm
    obtain ⟨ψ, ⟨h₁, h₂, h₃⟩, hψ⟩ := existsUnique_wedgeLift hs
      (φ := ω.map ((leftHomEquiv X₀ X).symm g)) (ε := ω.map (Join.edge X 0)) (r := r)
      (t := t.hom.right) (hedge X) (fun i hi ↦ hedge X₀ i ((congrFun hε i).symm.trans
        (congrArg (Option.bind · (ω.map (Join.edge X 0))) hi)))
      (t.hom.w.symm.trans ((congrArg (· ≫ inl _ r) hε.symm).trans (Category.assoc _ _ _)))
      fun z ↦ num X (c z)
    refine ⟨⟨ObjectProperty.homMk { left := (leftHomEquiv X₀ X).symm g, right := ψ, w := h₁.symm },
      ObjectProperty.hom_ext _ (CommaMorphism.ext (Subsingleton.elim
        (α := (Join.left X₀ : Join (DeltaN.{u} 1)ᵒᵖ (Fin 1)) ⟶ Join.right 0) _ _) h₂)⟩,
      ⟨(leftHomEquiv X₀ X).apply_symm_apply g, h₃⟩, fun f hf ↦ Subtype.ext
        (ObjectProperty.hom_ext _ (CommaMorphism.ext ?_ ?_))⟩
    · exact ((leftHomEquiv X₀ X).eq_symm_apply).2 hf.1
    · refine hψ _ ⟨?_, congrArg (fun φ ↦ φ.hom.right) f.2, hf.2⟩
      exact f.1.hom.w.symm.trans (congrArg (fun φ ↦ ω.map φ ≫ inl _ r)
        (((leftHomEquiv X₀ X).eq_symm_apply).2 hf.1))
  choose G hG hu using key
  have hbij : ∀ X, Function.Bijective (G X) := fun X ↦ by
    constructor
    · rintro ⟨g, c⟩ ⟨g', c'⟩ h
      obtain rfl : g = g' := (hG X _).1.symm.trans (h ▸ (hG X (g', c')).1)
      refine Prod.ext rfl (funext fun z ↦ (num X).injective (Fin.castAdd_injective _ r.card
        (Option.some.inj (((hG X _).2 z).symm.trans (h ▸ (hG X (g, c')).2 z)))))
    · intro f
      have hf : ∀ z : S, ∃ j, f.1.hom.right z.1 = inl (ω.obj (.left X)) r (num X j) := fun z ↦ by
        obtain ⟨i, hi⟩ := z.2.1
        obtain ⟨j, hj⟩ := exists_eq_inl (ε := ω.map (Join.edge X 0)) (ψ := f.1.hom.right) (z := z.1)
          (i := i) ((congrFun (congrArg (fun φ ↦ φ.hom.right) f.2) z.1).trans hi)
        exact ⟨(num X).symm j, by rw [hj, Equiv.apply_symm_apply]⟩
      choose c hc using hf
      exact ⟨(leftHomEquiv X₀ X f.1.hom.left, c), (hu X _ f ⟨rfl, hc⟩).symm⟩
  refine ⟨X₀.unop.shape 0, S, Subtype.finite, fun X ↦ (Equiv.ofBijective _ (hbij X)).symm,
    fun {X Y} g f hf ↦ ?_⟩
  obtain ⟨⟨g₀, c⟩, rfl⟩ := (hbij X).2 f
  rw [Equiv.symm_apply_eq, Equiv.ofBijective_symm_apply_apply]
  refine hu Y _ _ ⟨congrArg (g.unop 0 ≫ ·) (hG X (g₀, c)).1, fun z ↦ ?_⟩
  refine (congrArg (Option.bind · (wedgeMap (ω.map ((Join.inclLeft _ _).map g)) r))
    ((hG X (g₀, c)).2 z)).trans ?_
  refine (congrFun (inl_desc (ω.map ((Join.inclLeft _ _).map g) ≫ inl _ r) (inr _ r)) _).trans ?_
  exact congrArg (Option.bind · (inl _ r)) (hnum g (c z))

end SemiInertAlong

end InfinityCat
