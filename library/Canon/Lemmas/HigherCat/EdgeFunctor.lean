import Canon.Lemmas.HigherCat.EdgeClass

/-!
# Functors on the homotopy category from values on paths and arrows

A functor out of the homotopy category of a simplicial space is given by an isomorphism for every
path of objects and a morphism for every arrow, compatible with the triangles of objects, with the
paths of arrows and with the composition witnesses.

A point of the space of arrows from `x` to `y` is an arrow `a` with a path `p` from its source to
`x` and a path `q` from its target to `y`. Its value is the inverse of the value of `p`, followed by
the values of `a` and `q`. An edge of the space of arrows is a path of arrows with two squares of
objects, so its ends have the same value.

## Main definitions

* `HigherCat.EdgeValues Y D`: values in a category `D` of the objects, the paths of objects and the
  arrows of a simplicial space `Y`.
* `HigherCat.EdgeValues.functor`: the functor that they give.

## Main results

* `HigherCat.EdgeValues.value_eq_of_edge`, `HigherCat.EdgeValues.value_comp`: the values of points
  of the spaces of arrows agree along edges and compose along composition witnesses.
* `HigherCat.EdgeValues.functor_map_homOfEdge`: the class of an arrow goes to its value.
-/

universe v u w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

open NUpleSimplicialSpace

/-- Values in a category `D` for the objects, the paths of objects and the arrows of a simplicial
space `Y`: objects go to objects, a path of objects to an isomorphism and an arrow to a morphism
between the values of their ends. For a triangle of objects the values of its sides compose, a path
of arrows gives a commuting square, a degenerate arrow has an identity as its value, and for a
composition witness the values of its faces compose. -/
structure EdgeValues (Y : SimplicialObject SSet.{u}) (D : Type w) [Category.{v} D] where
  /-- The value of an object. -/
  obj : (Y _⦋0⦌) _⦋0⦌ → D
  /-- The value of a path of objects. -/
  path : ∀ (x y : (Y _⦋0⦌) _⦋0⦌) (p : (Y _⦋0⦌) _⦋1⦌), (Y _⦋0⦌).δ 1 p = x → (Y _⦋0⦌).δ 0 p = y →
    (obj x ⟶ obj y)
  isIso_path : ∀ x y p h₀ h₁, IsIso (path x y p h₀ h₁)
  /-- The value of an arrow. -/
  arrow : ∀ (x y : (Y _⦋0⦌) _⦋0⦌) (a : (Y _⦋1⦌) _⦋0⦌), edgeSource Y a = x → edgeTarget Y a = y →
    (obj x ⟶ obj y)
  path_triangle : ∀ (x y z : (Y _⦋0⦌) _⦋0⦌) (t : (Y _⦋0⦌) _⦋2⦌) hx hy hy' hz hx' hz',
    path x y ((Y _⦋0⦌).δ 2 t) hx hy ≫ path y z ((Y _⦋0⦌).δ 0 t) hy' hz =
      path x z ((Y _⦋0⦌).δ 1 t) hx' hz'
  arrow_path : ∀ (x y x' y' : (Y _⦋0⦌) _⦋0⦌) (A : (Y _⦋1⦌) _⦋1⦌) hx hy hx' hy' hs hs' ht ht',
    arrow x y ((Y _⦋1⦌).δ 1 A) hx hy ≫ path y y' ((Y.δ 0).app (op ⦋1⦌) A) ht ht' =
      path x x' ((Y.δ 1).app (op ⦋1⦌) A) hs hs' ≫ arrow x' y' ((Y _⦋1⦌).δ 0 A) hx' hy'
  arrow_degenerate : ∀ x h h', arrow x x ((Y.σ 0).app (op ⦋0⦌) x) h h' = 𝟙 (obj x)
  arrow_comp : ∀ (x y z : (Y _⦋0⦌) _⦋0⦌) (t : (Y _⦋2⦌) _⦋0⦌) hx hy hy' hz hx' hz',
    arrow x y ((Y.δ 2).app (op ⦋0⦌) t) hx hy ≫ arrow y z ((Y.δ 0).app (op ⦋0⦌) t) hy' hz =
      arrow x z ((Y.δ 1).app (op ⦋0⦌) t) hx' hz'

/-- The edge of a map from the interval starts where the map does. -/
theorem δ_one_yonedaEquiv {K : SSet.{u}} {x : K _⦋0⦌} {γ : Δ[1] ⟶ K}
    (h : intervalVertex 0 ≫ γ = SSet.const x) : K.δ 1 (SSet.yonedaEquiv γ) = x :=
  (edgeOfEndpoints γ h rfl).src_eq.trans (SSet.yonedaEquiv_const x)

/-- The edge of a map from the interval ends where the map does. -/
theorem δ_zero_yonedaEquiv {K : SSet.{u}} {x : K _⦋0⦌} {γ : Δ[1] ⟶ K}
    (h : intervalVertex 1 ≫ γ = SSet.const x) : K.δ 0 (SSet.yonedaEquiv γ) = x :=
  (edgeOfEndpoints γ rfl h).tgt_eq.trans (SSet.yonedaEquiv_const x)

/-- A family of paths that is the path along `γ` at an end point `i` of the interval, as a map of
the square, restricts to `γ` at this end point. -/
theorem lift_id_const_comp_uncurry {Z : SSet.{u}} {P : Δ[1] ⟶ pathSpace Z} {γ : Δ[1] ⟶ Z}
    {i : Fin 2} (h : intervalVertex i ≫ P = pathSpace.ofHom γ) :
    lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ MonoidalClosed.uncurry P = γ := by
  have k := congrArg
    (lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫ MonoidalClosed.uncurry ·) h
  simp only [MonoidalClosed.uncurry_natural_left, whiskerLeft_intervalVertex, pathSpace.ofHom,
    MonoidalClosed.uncurry_curry, Category.assoc, lift_fst_assoc, Category.id_comp] at k
  exact k

section Points

variable {Y : SimplicialObject SSet.{u}} {x y z : (Y _⦋0⦌) _⦋0⦌}

/-- A point of the space of arrows determines its arrow and its two paths. -/
theorem mapSpace.pathPoint_injective {a a' : (Y _⦋1⦌) _⦋0⦌} {p q p' q' : Δ[1] ⟶ Y _⦋0⦌}
    {hp₀ hp₁ hq₀ hq₁ hp₀' hp₁' hq₀' hq₁'}
    (h : mapSpace.pathPoint Y (x := x) (y := y) a p q hp₀ hp₁ hq₀ hq₁ =
      mapSpace.pathPoint Y a' p' q' hp₀' hp₁' hq₀' hq₁') : a = a' ∧ p = p' ∧ q = q' := by
  have h₁ := congrArg (· ≫ hoPullback.fst _ _) h
  have h₂ := congrArg (· ≫ hoPullback.path _ _) h
  simp only [mapSpace.pathPoint, hoPullback.mk_fst, hoPullback.mk_path] at h₁ h₂
  replace h₁ := congrArg SSet.yonedaEquiv h₁
  rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h₁
  replace h₂ := congrArg (lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫ ·)
    (MonoidalClosed.curry_injective h₂)
  simp only [lift_fst_assoc, Category.id_comp] at h₂
  exact ⟨h₁, by simpa using congrArg (· ≫ fst _ _) h₂, by simpa using congrArg (· ≫ snd _ _) h₂⟩

/-- Every composition witness is given by a triangle with paths of objects from its vertices. -/
theorem compSpace.exists_eq_pathPoint (φ : Δ[0] ⟶ compSpace Y x y z) :
    ∃ (t : (Y _⦋2⦌) _⦋0⦌) (p q r : Δ[1] ⟶ Y _⦋0⦌)
      (hp₀ : intervalVertex 0 ≫ p = SSet.const (triangleVertex Y t 0))
      (hp₁ : intervalVertex 1 ≫ p = SSet.const x)
      (hq₀ : intervalVertex 0 ≫ q = SSet.const (triangleVertex Y t 1))
      (hq₁ : intervalVertex 1 ≫ q = SSet.const y)
      (hr₀ : intervalVertex 0 ≫ r = SSet.const (triangleVertex Y t 2))
      (hr₁ : intervalVertex 1 ≫ r = SSet.const z),
      φ = compSpace.pathPoint Y t p q r hp₀ hp₁ hq₀ hq₁ hr₀ hr₁ := by
  obtain ⟨ρ, hρ⟩ := pathSpace.exists_ofHom_eq (φ ≫ hoPullback.path _ _)
  have ha := eq_const_yonedaEquiv (φ ≫ hoPullback.fst _ _)
  have hb : φ ≫ hoPullback.snd _ _ = 𝟙 Δ[0] := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have c₀ : (φ ≫ hoPullback.fst _ _) ≫ _ = (φ ≫ hoPullback.path _ _) ≫ pathSpace.ev _ 0 :=
    (Category.assoc _ _ _).trans ((congrArg (φ ≫ ·) (hoPullback.condition₀ _ _)).trans
      (Category.assoc _ _ _).symm)
  have c₁ : (φ ≫ hoPullback.snd _ _) ≫ _ = (φ ≫ hoPullback.path _ _) ≫ pathSpace.ev _ 1 :=
    (Category.assoc _ _ _).trans ((congrArg (φ ≫ ·) (hoPullback.condition₁ _ _)).trans
      (Category.assoc _ _ _).symm)
  rw [← hρ, pathSpace.ofHom_ev, ha, comp_lift, comp_lift, SSet.const_comp, SSet.const_comp,
    SSet.const_comp] at c₀
  rw [← hρ, pathSpace.ofHom_ev, hb, Category.id_comp] at c₁
  refine ⟨SSet.yonedaEquiv (φ ≫ hoPullback.fst _ _), ρ ≫ fst _ _, ρ ≫ snd _ _ ≫ fst _ _,
    ρ ≫ snd _ _ ≫ snd _ _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Category.assoc, ← c₀, lift_fst]
  · rw [← Category.assoc, ← c₁, lift_fst]
  · rw [← Category.assoc, ← c₀, lift_snd_assoc, lift_fst]
  · rw [← Category.assoc, ← c₁, lift_snd_assoc, lift_fst]
  · rw [← Category.assoc, ← c₀, lift_snd_assoc, lift_snd]
  · rw [← Category.assoc, ← c₁, lift_snd_assoc, lift_snd]
  · refine (hoPullback.mk_eta φ).symm.trans (hoPullback.mk_congr _ _ ha hb
      (hρ.symm.trans (congrArg pathSpace.ofHom ?_)))
    ext : 1
    · simp
    · ext : 1 <;> simp

end Points

namespace EdgeValues

section Values

variable {Y : SimplicialObject SSet.{u}} {D : Type w} [Category.{v} D] (V : EdgeValues Y D)
  {x y z : (Y _⦋0⦌) _⦋0⦌}

/-! ### Values of paths -/

/-- The value of a path of objects that is given as a map from the interval. -/
def pathMap (γ : Δ[1] ⟶ Y _⦋0⦌) (h₀ : intervalVertex 0 ≫ γ = SSet.const x)
    (h₁ : intervalVertex 1 ≫ γ = SSet.const y) : V.obj x ⟶ V.obj y :=
  V.path x y (SSet.yonedaEquiv γ) (δ_one_yonedaEquiv h₀) (δ_zero_yonedaEquiv h₁)

instance (γ : Δ[1] ⟶ Y _⦋0⦌) (h₀ : intervalVertex 0 ≫ γ = SSet.const x)
    (h₁ : intervalVertex 1 ≫ γ = SSet.const y) : IsIso (V.pathMap γ h₀ h₁) :=
  V.isIso_path ..

/-- The value of a path depends only on the path. -/
theorem path_congr {p p' : (Y _⦋0⦌) _⦋1⦌} (h : p = p') (h₀ h₁) :
    V.path x y p h₀ h₁ = V.path x y p' (h ▸ h₀) (h ▸ h₁) := by
  subst h
  rfl

/-- The values of the sides of a triangle of objects compose. -/
theorem path_comp {t : (Y _⦋0⦌) _⦋2⦌} {a b c : (Y _⦋0⦌) _⦋1⦌} (ha : (Y _⦋0⦌).δ 2 t = a)
    (hb : (Y _⦋0⦌).δ 0 t = b) (hc : (Y _⦋0⦌).δ 1 t = c) (a₀ a₁ b₀ b₁ c₀ c₁) :
    V.path x y a a₀ a₁ ≫ V.path y z b b₀ b₁ = V.path x z c c₀ c₁ := by
  subst ha hb hc
  exact V.path_triangle ..

/-- The value of a constant path is the identity. -/
theorem pathMap_const (h₀ : intervalVertex 0 ≫ (SSet.const x : Δ[1] ⟶ Y _⦋0⦌) = SSet.const x)
    (h₁ : intervalVertex 1 ≫ (SSet.const x : Δ[1] ⟶ Y _⦋0⦌) = SSet.const x) :
    V.pathMap (SSet.const x) h₀ h₁ = 𝟙 (V.obj x) := by
  have h : ∀ i : Fin 3, (Y _⦋0⦌).δ i ((Y _⦋0⦌).map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op x) =
      SSet.yonedaEquiv (SSet.const x : Δ[1] ⟶ Y _⦋0⦌) := fun i =>
    (Functor.map_comp_apply (Y _⦋0⦌) _ _ x).symm.trans
      (congrArg (fun θ : ⦋1⦌ ⟶ ⦋0⦌ => (Y _⦋0⦌).map θ.op x)
        (SimplexCategory.isTerminalZero.hom_ext _ _))
  rw [← cancel_epi (V.pathMap (SSet.const x) h₀ h₁), Category.comp_id]
  exact V.path_comp (h 2) (h 0) (h 1) _ _ _ _ _ _

/-- The values of the four sides `l`, `t`, `b`, `r` of a square of objects commute. -/
theorem pathMap_square {x' y' : (Y _⦋0⦌) _⦋0⦌} (h : Δ[1] ⊗ Δ[1] ⟶ Y _⦋0⦌)
    {l r b t : Δ[1] ⟶ Y _⦋0⦌}
    (hl : lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ h = l)
    (hr : lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ h = r)
    (hb : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ h = b)
    (ht : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ h = t)
    (l₀ : intervalVertex 0 ≫ l = SSet.const x) (l₁ : intervalVertex 1 ≫ l = SSet.const y)
    (t₀ : intervalVertex 0 ≫ t = SSet.const y) (t₁ : intervalVertex 1 ≫ t = SSet.const y')
    (b₀ : intervalVertex 0 ≫ b = SSet.const x) (b₁ : intervalVertex 1 ≫ b = SSet.const x')
    (r₀ : intervalVertex 0 ≫ r = SSet.const x') (r₁ : intervalVertex 1 ≫ r = SSet.const y') :
    V.pathMap l l₀ l₁ ≫ V.pathMap t t₀ t₁ = V.pathMap b b₀ b₁ ≫ V.pathMap r r₀ r₁ := by
  let e : (Δ[1] : SSet.{u}) _⦋1⦌ := SSet.yonedaEquiv (𝟙 _)
  have key : ∀ (i : Fin 3) (j k : Fin 2) (g : Δ[1] ⟶ Δ[1] ⊗ Δ[1]) {c : Δ[1] ⟶ Y _⦋0⦌}, g ≫ h = c →
      (Δ[1] ⊗ Δ[1] : SSet.{u}).δ i ((Δ[1] : SSet.{u}).σ j e, (Δ[1] : SSet.{u}).σ k e) =
        SSet.yonedaEquiv g →
      (Y _⦋0⦌).δ i (h.app (op ⦋2⦌) ((Δ[1] : SSet.{u}).σ j e, (Δ[1] : SSet.{u}).σ k e)) =
        SSet.yonedaEquiv c := by
    rintro i j k g _ rfl hg
    exact (SSet.δ_naturality_apply h i _).symm.trans
      ((congrArg (h.app (op ⦋1⦌)) hg).trans (SSet.yonedaEquiv_comp g h).symm)
  have ext : ∀ a b : (Δ[1] ⊗ Δ[1] : SSet.{u}) _⦋1⦌, (∀ i, a.1 i = b.1 i) → (∀ i, a.2 i = b.2 i) →
      a = b := fun a b h h' => Prod.ext (SSet.stdSimplex.ext _ _ h) (SSet.stdSimplex.ext _ _ h')
  have k₁ := key 1 1 0 (lift (𝟙 _) (𝟙 _)) rfl (ext _ _ (by decide) (by decide))
  have k₂ := key 2 1 0 _ hl (ext _ _ (by decide) (by decide))
  have k₃ := key 0 1 0 _ ht (ext _ _ (by decide) (by decide))
  refine (V.path_comp k₂ k₃ k₁ _ _ _ _ ?_ ?_).trans
    (V.path_comp (key 2 0 1 _ hb (ext _ _ (by decide) (by decide)))
      (key 0 0 1 _ hr (ext _ _ (by decide) (by decide)))
      (key 1 0 1 (lift (𝟙 _) (𝟙 _)) rfl (ext _ _ (by decide) (by decide))) _ _ _ _ _ _).symm
  · exact (congrArg _ k₁.symm).trans ((SSet.δ_comp_δ_self_apply (i := 1) _).trans
      ((congrArg _ k₂).trans (δ_one_yonedaEquiv l₀)))
  · exact (congrArg _ k₁.symm).trans ((SSet.δ_comp_δ_self_apply (i := 0) _).symm.trans
      ((congrArg _ k₃).trans (δ_zero_yonedaEquiv t₁)))

/-- A path of arrows gives a commuting square of values. -/
theorem arrow_pathMap {x' y' : (Y _⦋0⦌) _⦋0⦌} {a a' : (Y _⦋1⦌) _⦋0⦌} {A : Δ[1] ⟶ Y _⦋1⦌}
    (h₀ : intervalVertex 0 ≫ A = SSet.const a) (h₁ : intervalVertex 1 ≫ A = SSet.const a')
    {s t : Δ[1] ⟶ Y _⦋0⦌} (hs : A ≫ Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op = s)
    (ht : A ≫ Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op = t) (hx hy hx' hy' hs₀ hs₁ ht₀ ht₁) :
    V.arrow x y a hx hy ≫ V.pathMap t ht₀ ht₁ = V.pathMap s hs₀ hs₁ ≫ V.arrow x' y' a' hx' hy' := by
  rw [← SimplexCategory.δ_one_eq_const] at hs
  rw [← SimplexCategory.δ_zero_eq_const] at ht
  have hs' : (Y.δ 1).app (op ⦋1⦌) (SSet.yonedaEquiv A) = SSet.yonedaEquiv s :=
    (SSet.yonedaEquiv_comp A (Y.δ 1)).symm.trans (congrArg SSet.yonedaEquiv hs)
  have ht' : (Y.δ 0).app (op ⦋1⦌) (SSet.yonedaEquiv A) = SSet.yonedaEquiv t :=
    (SSet.yonedaEquiv_comp A (Y.δ 0)).symm.trans (congrArg SSet.yonedaEquiv ht)
  obtain rfl := δ_one_yonedaEquiv h₀
  obtain rfl := δ_zero_yonedaEquiv h₁
  unfold pathMap
  rw [V.path_congr hs'.symm, V.path_congr ht'.symm]
  exact V.arrow_path ..

/-! ### Values of points of the spaces of arrows -/

/-- The value of an arrow with a path `p` from its source to `x` and a path `q` from its target to
`y`: the inverse of the value of `p`, followed by the values of the arrow and of `q`. -/
noncomputable def spanMap (a : (Y _⦋1⦌) _⦋0⦌) (p q : Δ[1] ⟶ Y _⦋0⦌)
    (hp₀ : intervalVertex 0 ≫ p = SSet.const (edgeSource Y a))
    (hp₁ : intervalVertex 1 ≫ p = SSet.const x)
    (hq₀ : intervalVertex 0 ≫ q = SSet.const (edgeTarget Y a))
    (hq₁ : intervalVertex 1 ≫ q = SSet.const y) : V.obj x ⟶ V.obj y :=
  inv (V.pathMap p hp₀ hp₁) ≫ V.arrow _ _ a rfl rfl ≫ V.pathMap q hq₀ hq₁

/-- The value of an arrow with paths, with other names for the source and the target. -/
theorem spanMap_eq_comp {s t : (Y _⦋0⦌) _⦋0⦌} {a : (Y _⦋1⦌) _⦋0⦌} {p q : Δ[1] ⟶ Y _⦋0⦌}
    (hs : edgeSource Y a = s) (ht : edgeTarget Y a = t) (hp₀ hp₁ hq₀ hq₁ hp₀' hq₀') :
    V.spanMap (x := x) (y := y) a p q hp₀ hp₁ hq₀ hq₁ =
      inv (V.pathMap (x := s) p hp₀' hp₁) ≫ V.arrow s t a hs ht ≫ V.pathMap q hq₀' hq₁ := by
  subst hs ht
  rfl

/-- The two ends of a path `A` of arrows, with squares `H` and `K` of objects that join their
sources to `x` and their targets to `y`, have the same value. -/
theorem spanMap_eq {a a' : (Y _⦋1⦌) _⦋0⦌} {A : Δ[1] ⟶ Y _⦋1⦌} {p q p' q' : Δ[1] ⟶ Y _⦋0⦌}
    {H K : Δ[1] ⊗ Δ[1] ⟶ Y _⦋0⦌} (h₀ : intervalVertex 0 ≫ A = SSet.const a)
    (h₁ : intervalVertex 1 ≫ A = SSet.const a')
    (hp : lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ H = p)
    (hp' : lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ H = p')
    (hA : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ H =
      A ≫ Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
    (hx : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ H = SSet.const x)
    (hq : lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ K = q)
    (hq' : lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ K = q')
    (hA' : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ K =
      A ≫ Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)
    (hy : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ K = SSet.const y)
    (hp₀ hp₁ hq₀ hq₁ hp₀' hp₁' hq₀' hq₁') :
    V.spanMap (x := x) (y := y) a p q hp₀ hp₁ hq₀ hq₁ =
      V.spanMap a' p' q' hp₀' hp₁' hq₀' hq₁' := by
  have e : ∀ {i : Fin 2} {b : (Y _⦋1⦌) _⦋0⦌}, intervalVertex i ≫ A = SSet.const b → ∀ j : Fin 2,
      intervalVertex i ≫ A ≫ Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op =
        SSet.const ((Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ j).op).app (op ⦋0⦌) b) := by
    intro i b h j
    rw [← Category.assoc, h, SSet.const_comp]
  have k₁ := V.pathMap_square H hp hp' hA hx hp₀ hp₁ (SSet.comp_const _ _) (SSet.comp_const _ _)
    (e h₀ 0) (e h₁ 0) hp₀' hp₁'
  have k₂ := V.pathMap_square K hq hq' hA' hy hq₀ hq₁ (SSet.comp_const _ _) (SSet.comp_const _ _)
    (e h₀ 1) (e h₁ 1) hq₀' hq₁'
  have k₃ := V.arrow_pathMap h₀ h₁ rfl rfl rfl rfl rfl rfl (e h₀ 0) (e h₁ 0) (e h₀ 1) (e h₁ 1)
  rw [pathMap_const, Category.comp_id] at k₁ k₂
  unfold spanMap
  rw [IsIso.inv_comp_eq, k₁, k₂, Category.assoc, IsIso.hom_inv_id_assoc, ← Category.assoc, k₃,
    Category.assoc]

/-- A point of a space of arrows has exactly one value. -/
theorem existsUnique_value (φ : (mapSpace Y x y) _⦋0⦌) : ∃! f : V.obj x ⟶ V.obj y,
    ∀ a p q hp₀ hp₁ hq₀ hq₁, SSet.yonedaEquiv (mapSpace.pathPoint Y a p q hp₀ hp₁ hq₀ hq₁) = φ →
      V.spanMap a p q hp₀ hp₁ hq₀ hq₁ = f := by
  obtain ⟨a, p, q, hp₀, hp₁, hq₀, hq₁, h⟩ :=
    mapSpace.exists_eq_pathPoint Y (SSet.yonedaEquiv.symm φ)
  have h' := (SSet.yonedaEquiv.symm_apply_eq.1 h).symm
  refine ⟨V.spanMap a p q hp₀ hp₁ hq₀ hq₁, ?_, fun f hf => (hf _ _ _ _ _ _ _ h').symm⟩
  rintro a' p' q' hp₀' hp₁' hq₀' hq₁' h''
  obtain ⟨rfl, rfl, rfl⟩ :=
    mapSpace.pathPoint_injective (SSet.yonedaEquiv.injective (h''.trans h'.symm))
  rfl

/-- The value of a point of a space of arrows. -/
noncomputable def value (φ : (mapSpace Y x y) _⦋0⦌) : V.obj x ⟶ V.obj y :=
  (V.existsUnique_value φ).choose

/-- The value of the point of an arrow with paths. -/
theorem value_pathPoint (a : (Y _⦋1⦌) _⦋0⦌) (p q : Δ[1] ⟶ Y _⦋0⦌) (hp₀ hp₁ hq₀ hq₁) :
    V.value (SSet.yonedaEquiv (mapSpace.pathPoint Y (x := x) (y := y) a p q hp₀ hp₁ hq₀ hq₁)) =
      V.spanMap a p q hp₀ hp₁ hq₀ hq₁ :=
  ((V.existsUnique_value _).choose_spec.1 _ _ _ _ _ _ _ rfl).symm

/-- The values of the two ends of an edge of a space of arrows agree. -/
theorem value_eq_of_edge {φ ψ : (mapSpace Y x y) _⦋0⦌} (e : SSet.Edge φ ψ) :
    V.value φ = V.value ψ := by
  obtain ⟨a, p, q, hp₀, hp₁, hq₀, hq₁, h⟩ :=
    mapSpace.exists_eq_pathPoint Y (SSet.yonedaEquiv.symm φ)
  obtain ⟨a', p', q', hp₀', hp₁', hq₀', hq₁', h'⟩ :=
    mapSpace.exists_eq_pathPoint Y (SSet.yonedaEquiv.symm ψ)
  obtain ⟨E, hE⟩ : ∃ E : Δ[1] ⟶ hoPullback (lift (Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (Y.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)) (lift (SSet.const x) (SSet.const y)),
      E = SSet.yonedaEquiv.symm e.edge := ⟨_, rfl⟩
  have e₀ : intervalVertex 0 ≫ E = mapSpace.pathPoint Y a p q hp₀ hp₁ hq₀ hq₁ :=
    (congrArg (intervalVertex 0 ≫ ·) hE).trans ((intervalVertex_zero_comp_edge e).trans
      ((SSet.yonedaEquiv_symm_zero _).symm.trans h))
  have e₁ : intervalVertex 1 ≫ E = mapSpace.pathPoint Y a' p' q' hp₀' hp₁' hq₀' hq₁' :=
    (congrArg (intervalVertex 1 ≫ ·) hE).trans ((intervalVertex_one_comp_edge e).trans
      ((SSet.yonedaEquiv_symm_zero _).symm.trans h'))
  have l := lift_id_const_comp_uncurry (P := E ≫ hoPullback.path _ _) (γ := lift p q) (i := 0)
    (by rw [← Category.assoc, e₀]; exact hoPullback.mk_path ..)
  have r := lift_id_const_comp_uncurry (P := E ≫ hoPullback.path _ _) (γ := lift p' q') (i := 1)
    (by rw [← Category.assoc, e₁]; exact hoPullback.mk_path ..)
  have b := (pathSpace.comp_ev (E ≫ hoPullback.path _ _) 0).symm
  have t := (pathSpace.comp_ev (E ≫ hoPullback.path _ _) 1).symm
  rw [Category.assoc, ← hoPullback.condition₀] at b
  rw [Category.assoc, ← hoPullback.condition₁, ← Category.assoc, comp_lift, SSet.comp_const,
    SSet.comp_const] at t
  rw [SSet.yonedaEquiv.symm_apply_eq.1 h, SSet.yonedaEquiv.symm_apply_eq.1 h', value_pathPoint,
    value_pathPoint]
  refine V.spanMap_eq (A := E ≫ hoPullback.fst _ _)
    (H := MonoidalClosed.uncurry (E ≫ hoPullback.path _ _) ≫ fst _ _)
    (K := MonoidalClosed.uncurry (E ≫ hoPullback.path _ _) ≫ snd _ _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    _ _ _ _ _ _ _ _
  · rw [← Category.assoc, e₀]
    exact hoPullback.mk_fst ..
  · rw [← Category.assoc, e₁]
    exact hoPullback.mk_fst ..
  · rw [reassoc_of% l, lift_fst]
  · rw [reassoc_of% r, lift_fst]
  · exact (congrArg (· ≫ fst _ _) b).trans (by simp)
  · exact (congrArg (· ≫ fst _ _) t).trans (by simp)
  · rw [reassoc_of% l, lift_snd]
  · rw [reassoc_of% r, lift_snd]
  · exact (congrArg (· ≫ snd _ _) b).trans (by simp)
  · exact (congrArg (· ≫ snd _ _) t).trans (by simp)

/-- The value of an arrow with constant paths is the value of the arrow. -/
theorem value_point (a : (Y _⦋1⦌) _⦋0⦌) (hx : edgeSource Y a = x) (hy : edgeTarget Y a = y) :
    V.value (mapSpace.point Y a hx hy) = V.arrow x y a hx hy := by
  rw [← mapSpace.yonedaEquiv_pathPoint_const, value_pathPoint,
    V.spanMap_eq_comp hx hy _ _ _ _ (SSet.comp_const _ _) (SSet.comp_const _ _),
    IsIso.inv_comp_eq, pathMap_const, pathMap_const, Category.id_comp, Category.comp_id]

/-- The value of an identity arrow is an identity. -/
theorem value_idPoint (x : (Y _⦋0⦌) _⦋0⦌) : V.value (mapSpace.idPoint Y x) = 𝟙 (V.obj x) := by
  rw [mapSpace.idPoint_eq_point, value_point, arrow_degenerate]

/-- The values of the first two arrows of a composition witness compose to the value of the
third. -/
theorem value_comp (t : (compSpace Y x y z) _⦋0⦌) :
    V.value ((compSpace.first Y x y z).app (op ⦋0⦌) t) ≫
        V.value ((compSpace.second Y x y z).app (op ⦋0⦌) t) =
      V.value ((compSpace.composite Y x y z).app (op ⦋0⦌) t) := by
  obtain ⟨t, rfl⟩ := SSet.yonedaEquiv.surjective t
  obtain ⟨t, p, q, r, hp₀, hp₁, hq₀, hq₁, hr₀, hr₁, rfl⟩ := compSpace.exists_eq_pathPoint t
  have e₁ := (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
    (compSpace.pathPoint_first Y t p q r hp₀ hp₁ hq₀ hq₁ hr₀ hr₁))
  have e₂ := (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
    (compSpace.pathPoint_second Y t p q r hp₀ hp₁ hq₀ hq₁ hr₀ hr₁))
  have e₃ := (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv
    (compSpace.pathPoint_composite Y t p q r hp₀ hp₁ hq₀ hq₁ hr₀ hr₁))
  have k := V.arrow_comp (triangleVertex Y t 0) (triangleVertex Y t 1) (triangleVertex Y t 2) t
    (edgeSource_δ Y t 2) (edgeTarget_δ Y t 2) (edgeSource_δ Y t 0) (edgeTarget_δ Y t 0)
    (edgeSource_δ Y t 1) (edgeTarget_δ Y t 1)
  rw [e₁, e₂, e₃, value_pathPoint, value_pathPoint, value_pathPoint,
    V.spanMap_eq_comp (s := triangleVertex Y t 0) (t := triangleVertex Y t 1) (edgeSource_δ Y t 2)
      (edgeTarget_δ Y t 2) _ _ _ _ hp₀ hq₀,
    V.spanMap_eq_comp (s := triangleVertex Y t 1) (t := triangleVertex Y t 2) (edgeSource_δ Y t 0)
      (edgeTarget_δ Y t 0) _ _ _ _ hq₀ hr₀,
    V.spanMap_eq_comp (s := triangleVertex Y t 0) (t := triangleVertex Y t 2) (edgeSource_δ Y t 1)
      (edgeTarget_δ Y t 1) _ _ _ _ hp₀ hr₀, ← k]
  simp only [Category.assoc, IsIso.hom_inv_id_assoc]

end Values

/-! ### The functor -/

variable {X : NUpleSimplicialSpace.{u} 1} {D : Type w} [Category.{v} D]

/-- Equivalent arrows have the same value. -/
theorem value_eq_of_isEquivalentObj (V : EdgeValues X.zeroSlice D) {x y : X.Obj}
    {a b : (X.homSpace x y).Obj} (h : IsEquivalentObj (X.homSpace x y) a b) :
    V.value (x := X.objZero x) (y := X.objZero y) a =
      V.value (x := X.objZero x) (y := X.objZero y) b := by
  rw [IsEquivalentObj] at h
  exact congrArg (SSet.π₀.lift (V.value (x := X.objZero x) (y := X.objZero y))
    fun _ _ => V.value_eq_of_edge) h

/-- The value of a class of arrows. -/
noncomputable def classValue (V : EdgeValues X.zeroSlice D) (x y : X.Obj) :
    Quot (IsEquivalentObj (X.homSpace x y)) → (V.obj (X.objZero x) ⟶ V.obj (X.objZero y)) :=
  Quot.lift (fun a : (X.homSpace x y).Obj => V.value (x := X.objZero x) (y := X.objZero y) a)
    fun _ _ => V.value_eq_of_isEquivalentObj

/-- The value of the class of an identity arrow is an identity. -/
theorem classValue_idHom (V : EdgeValues X.zeroSlice D) (x : X.Obj) :
    V.classValue x x (Quot.mk _ (X.idHom x)) = 𝟙 (V.obj (X.objZero x)) := by
  rw [X.idHom_eq_idPoint]
  exact V.value_idPoint _

/-- The values of the classes of the first two arrows of a composition witness compose to the value
of the class of the third. -/
theorem classValue_comp (V : EdgeValues X.zeroSlice D) (x y z : X.Obj)
    (t : (X.compSpace x y z).Obj) :
    V.classValue x y (Quot.mk _ (objMap (X.compFirst x y z) t)) ≫
        V.classValue y z (Quot.mk _ (objMap (X.compSecond x y z) t)) =
      V.classValue x z (Quot.mk _ (objMap (X.compComposite x y z) t)) :=
  V.value_comp (x := X.objZero x) (y := X.objZero y) (z := X.objZero z) t

/-- **The functor of the values.** The class of an arrow `a` with a path `p` from its source to `x`
and a path `q` from its target to `y` goes to the inverse of the value of `p`, followed by the
values of `a` and `q`. -/
noncomputable def functor (V : EdgeValues X.zeroSlice D) : hoCat X ⥤ D :=
  hoCat.lift (fun x => V.obj (X.objZero x)) V.classValue V.classValue_idHom V.classValue_comp

/-- The functor of the values on objects. -/
theorem functor_obj (V : EdgeValues X.zeroSlice D) (x : X.Obj) :
    V.functor.obj (hoCat.mk x) = V.obj (X.objZero x) :=
  rfl

/-- The functor of the values on the class of an arrow. -/
theorem functor_map_homOfEdge (V : EdgeValues X.zeroSlice D) {x y : X.Obj}
    (a : (X.zeroSlice _⦋1⦌) _⦋0⦌) (hs : edgeSource X.zeroSlice a = X.objZero x)
    (ht : edgeTarget X.zeroSlice a = X.objZero y) :
    V.functor.map (hoCat.homOfEdge a hs ht) = V.arrow _ _ a hs ht :=
  (hoCat.lift_map_homMk (fun x => V.obj (X.objZero x)) V.classValue V.classValue_idHom
    V.classValue_comp (hoCat.edgeArrow X a hs ht)).trans (V.value_point a hs ht)

end EdgeValues

end HigherCat
