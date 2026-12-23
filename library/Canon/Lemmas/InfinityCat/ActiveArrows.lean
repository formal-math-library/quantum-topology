/-
A map to the nerve of the opposite of the simplex category without good relative tensor
products.
-/
import Canon.InfinityCat.RelativeTensor
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.SymmetricMonoidal

/-!
# Active morphisms into cellular objects: no good relative tensor products

The category `ActArrow` has as objects the active morphisms of the simplex category into
objects with a cellular morphism to `[2]`; it is taken with the direction of the opposite of
the simplex category, and `ActArrow.proj` keeps the source of the active morphism.  The
identities of the cellular objects over `[2]` form an algebra `ActArrow.taut` for the nerve of
`ActArrow.proj`: the universal pair of bimodules over a common algebra.  Its two-sided bar
construction has an active pushforward to the fibre over `[1]`, the simplicial object of the
active morphisms from `[1]` to the objects `[a + 2]`, and this simplicial object has no cocone
in the fibre: the nerve of `ActArrow.proj` does not have good relative tensor products.

## Main results

* `InfinityCat.IsInertMap.exists_comp_eq`, `InfinityCat.IsInertMap.eq_of_comp_eq`: active and
  inert morphisms of the simplex category are orthogonal.
* `InfinityCat.exists_cocone_of_fibre`: a cocone in a fibre of the nerve of a functor is a
  cocone of the category whose legs lie over identities.
* `InfinityCat.ActArrow.isDeltaAlg_nerveMap_taut`: the identities form an algebra.
* `InfinityCat.ActArrow.isActivePushforward_nerveHomotopy_push`: the active pushforward of its
  bar construction.
* `InfinityCat.ActArrow.not_exists_cocone_pushedFibre`: this active pushforward has no cocone
  in the fibre over `[1]`.
* `InfinityCat.ActArrow.not_hasGoodRelativeTensorProducts_nerveMap_proj`: the nerve of
  `ActArrow.proj` does not have good relative tensor products.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-! ### Active and inert morphisms are orthogonal -/

/-- An inert morphism of the simplex category is injective: a morphism that becomes equal to
another after an inert morphism is equal to it. -/
theorem IsInertMap.eq_of_comp_eq {b c d : SimplexCategory} {g : b ⟶ d} (hg : IsInertMap g)
    {h h' : c ⟶ b} (w : h ≫ g = h' ≫ g) : h = h' := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun y => Fin.ext ?_))
  have e : g.toOrderHom (h.toOrderHom y) = g.toOrderHom (h'.toOrderHom y) :=
    congrArg (fun f : c ⟶ d => f.toOrderHom y) w
  have e1 := hg (h.toOrderHom y)
  have e2 := hg (h'.toOrderHom y)
  have e3 : ((g.toOrderHom (h.toOrderHom y) : Fin _) : ℕ) = g.toOrderHom (h'.toOrderHom y) :=
    congrArg Fin.val e
  omega

/-- A morphism of the simplex category whose values lie between the values of an inert
morphism `g` at the least and at the greatest element factors through `g`. -/
theorem IsInertMap.exists_comp_eq {b c d : SimplexCategory} {g : b ⟶ d} (hg : IsInertMap g)
    (h : c ⟶ d) (h0 : (g.toOrderHom 0 : ℕ) ≤ h.toOrderHom 0)
    (h1 : (h.toOrderHom (Fin.last _) : ℕ) ≤ g.toOrderHom (Fin.last _)) :
    ∃ h' : c ⟶ b, h' ≫ g = h := by
  have hlast : ((g.toOrderHom (Fin.last _) : Fin _) : ℕ) = (g.toOrderHom 0 : ℕ) + b.len := by
    have := hg (Fin.last _)
    rw [Fin.val_last] at this
    exact this
  have hle : ∀ y, ((h.toOrderHom 0 : Fin _) : ℕ) ≤ h.toOrderHom y ∧
      ((h.toOrderHom y : Fin _) : ℕ) ≤ h.toOrderHom (Fin.last _) := fun y =>
    ⟨h.toOrderHom.monotone (Fin.zero_le y), h.toOrderHom.monotone (Fin.le_last y)⟩
  refine ⟨SimplexCategory.mkHom
    { toFun := fun y => ⟨(h.toOrderHom y : ℕ) - (g.toOrderHom 0 : ℕ), by
        have := hle y
        omega⟩
      monotone' := fun y y' hy => by
        have : ((h.toOrderHom y : Fin _) : ℕ) ≤ h.toOrderHom y' := h.toOrderHom.monotone hy
        simp only [Fin.le_def]
        omega }, ?_⟩
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun y => Fin.ext ?_))
  have e := hg ⟨(h.toOrderHom y : ℕ) - (g.toOrderHom 0 : ℕ), by
    have := hle y
    omega⟩
  have := hle y
  change ((g.toOrderHom ⟨(h.toOrderHom y : ℕ) - (g.toOrderHom 0 : ℕ), _⟩ : Fin _) : ℕ) = _
  rw [e]
  change (g.toOrderHom 0 : ℕ) + ((h.toOrderHom y : ℕ) - (g.toOrderHom 0 : ℕ)) = _
  omega


/-- A cellular morphism to `[2]` that takes the values `0` and `2` takes the value `1`. -/
theorem IsCellularMap.exists_eq_one {m : SimplexCategory} {c : m ⟶ ⦋2⦌} (hc : IsCellularMap c)
    {a₀ a₁ : Fin (m.len + 1)} (h₀ : c.toOrderHom a₀ = 0) (h₁ : c.toOrderHom a₁ = 2) :
    ∃ y, c.toOrderHom y = 1 := by
  by_contra hne
  have key : ∀ y, (c.toOrderHom y : ℕ) = 0 := by
    intro y
    induction y using Fin.induction with
    | zero =>
      have h : ((c.toOrderHom 0 : Fin 3) : ℕ) ≤ (c.toOrderHom a₀ : Fin 3) :=
        c.toOrderHom.monotone (Fin.zero_le a₀)
      rw [h₀] at h
      exact Nat.le_zero.1 h
    | succ i ih =>
      have h := hc i
      have hne' : ((c.toOrderHom i.succ : Fin 3) : ℕ) ≠ 1 := fun e => hne ⟨i.succ, Fin.ext e⟩
      omega
  have h := key a₁
  rw [h₁] at h
  exact absurd h (by decide)

/-! ### Cocones in a fibre of the nerve of a functor -/

section Fibre

variable {J E B : Type u} [Category.{v} J] [Category.{v} E] [Category.{v} B]

/-- Restricting a constant map to a nerve to `{k} × Δ[1]` gives the edge of an identity. -/
theorem component_const_nerve {K : SSet.{max u v}} (b : B) (k : K _⦋0⦌) :
    yonedaEquiv (lift (const k) (𝟙 Δ[1]) ≫
      (SSet.const (nerveEquiv.symm b) : K ⊗ Δ[1] ⟶ nerve B)) = ComposableArrows.mk₁ (𝟙 b) := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  change 𝟙 b = 𝟙 _ ≫ 𝟙 b ≫ 𝟙 _
  rw [Category.id_comp, Category.id_comp]

/-- A map from the cylinder on the nerve of `J` to a fibre of the nerve of a functor `P` that
restricts to the nerve of `F` over the vertex `0` and is constant over the vertex `1` is a
cocone under `F` whose legs lie over identities. -/
theorem exists_cocone_of_fibre (P : E ⥤ B) (F : J ⥤ E) (b : B)
    (h : nerve J ⊗ Δ[1] ⟶ (fibre (nerveMap P) (nerveEquiv.symm b) : SSet.{max u v}))
    (x : (fibre (nerveMap P) (nerveEquiv.symm b) : SSet.{max u v}) _⦋0⦌)
    (h₀ : ι₀ ≫ h ≫ (fibre (nerveMap P) (nerveEquiv.symm b)).ι = nerveMap F)
    (h₁ : ι₁ ≫ h = const x) :
    ∃ (xo : E) (θ : F ⟶ (Functor.const J).obj xo), ∀ j,
      ∃ e : P.obj (F.obj j) = P.obj xo, P.map (θ.app j) = eqToHom e := by
  have h₁' : ι₁ ≫ h ≫ (fibre (nerveMap P) (nerveEquiv.symm b)).ι =
      nerveMap ((Functor.const J).obj (nerveEquiv x.1)) := by
    rw [← Category.assoc, h₁, const_comp, nerveMap_const]
    exact congrArg SSet.const (Equiv.symm_apply_apply nerveEquiv x.1).symm
  refine ⟨nerveEquiv x.1, homotopyTransformation _ h₀ h₁', fun j => ?_⟩
  have e := component_nerveHomotopy (homotopyTransformation _ h₀ h₁') j
  rw [← eq_nerveHomotopy _ h₀ h₁'] at e
  have c₂ : (h ≫ (fibre (nerveMap P) (nerveEquiv.symm b)).ι) ≫ nerveMap P =
      const (nerveEquiv.symm b) :=
    (Category.assoc _ _ _).trans ((congrArg (h ≫ ·)
      (fibre_ι_comp (nerveMap P) (nerveEquiv.symm b))).trans (comp_const h _))
  have c₃ : yonedaEquiv (lift (const (nerveEquiv.symm j)) (𝟙 Δ[1]) ≫
      (h ≫ (fibre (nerveMap P) (nerveEquiv.symm b)).ι) ≫ nerveMap P) =
        ComposableArrows.mk₁ (𝟙 b) := by
    rw [c₂]
    exact component_const_nerve b _
  obtain ⟨e₁, e₂, e₃⟩ := (mk₁_eq_mk₁_iff _ _).1 ((nerveMap_app_mk₁ P _).symm.trans
    ((congrArg ((nerveMap P).app _) e).symm.trans ((component_comp _ _ _).symm.trans c₃)))
  refine ⟨e₁.trans e₂.symm, e₃.trans ?_⟩
  rw [Category.id_comp, eqToHom_trans]

end Fibre

/-! ### Active morphisms into the cellular objects over `[2]` -/

/-- An active morphism of `Δ` into a cellular object over `[2]`: an object `src`, an object
`mid` with a cellular morphism to `[2]`, and an active morphism from `src` to `mid`. -/
structure ActArrow : Type u where
  /-- The source of the active morphism. -/
  src : DeltaN.{u} 1
  /-- The target of the active morphism. -/
  mid : DeltaN.{u} 1
  /-- The active morphism. -/
  act : src ⟶ mid
  /-- The cellular morphism to `[2]`. -/
  cell : mid ⟶ DeltaN.of DeltaN.two
  /-- The first morphism is active. -/
  isActive : DeltaN.IsActive act
  /-- The second morphism is cellular. -/
  isCellular : DeltaN.IsCellular cell

namespace ActArrow

/-- The category of active morphisms into cellular objects over `[2]`, with the direction of
the opposite of `Δ`: a morphism from `a` to `b` is a pair of a morphism from the source of `b`
to the source of `a` and a morphism over `[2]` from the target of `b` to the target of `a`,
commuting with the two active morphisms. -/
instance category : Category.{0} ActArrow.{u} where
  Hom a b := {t : (b.src ⟶ a.src) × (b.mid ⟶ a.mid) //
    b.act ≫ t.2 = t.1 ≫ a.act ∧ t.2 ≫ a.cell = b.cell}
  id a := ⟨(𝟙 _, 𝟙 _), (Category.comp_id _).trans (Category.id_comp _).symm, Category.id_comp _⟩
  comp f g := ⟨(g.1.1 ≫ f.1.1, g.1.2 ≫ f.1.2), by
    rw [← Category.assoc, g.2.1, Category.assoc, f.2.1, Category.assoc], by
    rw [Category.assoc, f.2.2, g.2.2]⟩
  id_comp f := Subtype.ext (Prod.ext (Category.comp_id _) (Category.comp_id _))
  comp_id f := Subtype.ext (Prod.ext (Category.id_comp _) (Category.id_comp _))
  assoc f g h := Subtype.ext (Prod.ext (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm)

/-- The functor to the opposite of `Δ` that keeps the source of the active morphism. -/
def proj : ActArrow.{u} ⥤ (DeltaN.{u} 1)ᵒᵖ where
  obj a := op a.src
  map f := f.1.1.op

/-- The functor from the opposite of the cellular objects over `[2]` that sends a cellular
object to its identity, an active morphism. -/
def taut : (DeltaN.CellOver.{u} DeltaN.two)ᵒᵖ ⥤ ActArrow.{u} where
  obj c := ⟨c.unop.obj.left, c.unop.obj.left, 𝟙 _, c.unop.obj.hom, fun _ => ⟨rfl, rfl⟩,
    c.unop.property⟩
  map g := ⟨(((DeltaN.cellular DeltaN.two).ι.map g.unop).left,
    ((DeltaN.cellular DeltaN.two).ι.map g.unop).left),
    (Category.id_comp _).trans (Category.comp_id _).symm, Over.w _⟩

/-- The identity of a cellular object over `[2]` goes, along an inert morphism, by a
coCartesian edge to the identity of the source: active and inert morphisms are orthogonal. -/
theorem isCoCartesianEdge_taut_map {c c' : (DeltaN.CellOver.{u} DeltaN.two)ᵒᵖ} (g : c ⟶ c')
    (hg : DeltaN.IsInert ((DeltaN.cellular.{u} DeltaN.two).ι.map g.unop).left) :
    IsCoCartesianEdge (nerveMap proj.{u}) (ComposableArrows.mk₁ (taut.map g)) := by
  rw [isCoCartesianEdge_nerveMap_mk₁_iff]
  intro z u w hw
  have hw' : w.unop ≫ ((DeltaN.cellular.{u} DeltaN.two).ι.map g.unop).left = u.1.1 :=
    congrArg Quiver.Hom.unop hw
  have hu : z.act ≫ u.1.2 = u.1.1 := u.2.1.trans (Category.comp_id _)
  have key : ∀ k, ∃ h' : z.mid.shape k ⟶ c'.unop.obj.left.shape k,
      h' ≫ ((DeltaN.cellular.{u} DeltaN.two).ι.map g.unop).left k = u.1.2 k := by
    intro k
    have e : ∀ y, (u.1.2 k).toOrderHom ((z.act k).toOrderHom y) =
        (((DeltaN.cellular.{u} DeltaN.two).ι.map g.unop).left k).toOrderHom
          ((w.unop k).toOrderHom y) := fun y =>
      congrArg (fun f : z.src ⟶ c.unop.obj.left => (f k).toOrderHom y) (hu.trans hw'.symm)
    refine (hg k).exists_comp_eq (u.1.2 k) ?_ ?_
    · have e0 := e 0
      rw [(z.isActive k).1] at e0
      exact le_of_le_of_eq
        (show ((((DeltaN.cellular.{u} DeltaN.two).ι.map g.unop).left k).toOrderHom 0 : ℕ) ≤
          (((DeltaN.cellular.{u} DeltaN.two).ι.map g.unop).left k).toOrderHom
            ((w.unop k).toOrderHom 0) from
          (((DeltaN.cellular.{u} DeltaN.two).ι.map g.unop).left k).toOrderHom.monotone
            (Fin.zero_le _)) (congrArg Fin.val e0).symm
    · have e1 := e (Fin.last _)
      rw [(z.isActive k).2] at e1
      exact le_of_eq_of_le (congrArg Fin.val e1)
        (show ((((DeltaN.cellular.{u} DeltaN.two).ι.map g.unop).left k).toOrderHom
            ((w.unop k).toOrderHom (Fin.last _)) : ℕ) ≤
          (((DeltaN.cellular.{u} DeltaN.two).ι.map g.unop).left k).toOrderHom (Fin.last _) from
          (((DeltaN.cellular.{u} DeltaN.two).ι.map g.unop).left k).toOrderHom.monotone
            (Fin.le_last _))
  choose h' hh' using key
  have hh : (h' : z.mid ⟶ c'.unop.obj.left) ≫
      ((DeltaN.cellular.{u} DeltaN.two).ι.map g.unop).left = u.1.2 := funext hh'
  have hmono : ∀ {X : DeltaN.{u} 1} (a b : X ⟶ c'.unop.obj.left),
      a ≫ ((DeltaN.cellular.{u} DeltaN.two).ι.map g.unop).left =
        b ≫ ((DeltaN.cellular.{u} DeltaN.two).ι.map g.unop).left → a = b := fun a b hab =>
    funext fun k => (hg k).eq_of_comp_eq (congrFun hab k)
  refine ⟨⟨(w.unop, h'), ?_, ?_⟩, ⟨rfl, Subtype.ext (Prod.ext hw' hh)⟩, ?_⟩
  · exact hmono _ _ ((Category.assoc _ _ _).trans ((congrArg (z.act ≫ ·) hh).trans
      (hu.trans (hw'.symm.trans
        (congrArg (· ≫ ((DeltaN.cellular.{u} DeltaN.two).ι.map g.unop).left)
          (Category.comp_id w.unop).symm)))))
  · exact (congrArg (h' ≫ ·) (Over.w ((DeltaN.cellular.{u} DeltaN.two).ι.map g.unop)).symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ c.unop.obj.hom) hh).trans u.2.2))
  · rintro ⟨⟨φ, k'⟩, h1, h2⟩ ⟨hφ, hk⟩
    have hφ' : φ = w.unop := congrArg Quiver.Hom.unop hφ
    have hk' : k' ≫ ((DeltaN.cellular.{u} DeltaN.two).ι.map g.unop).left = u.1.2 :=
      congrArg (fun t => t.1.2) hk
    exact Subtype.ext (Prod.ext hφ' (hmono _ _ (hk'.trans hh.symm)))

/-- The functor of the identities is an algebra over the cellular objects over `[2]`. -/
theorem isDeltaAlg_nerveMap_taut :
    IsDeltaAlg (NDelta.cellOverProj.{u} DeltaN.two) (nerveMap proj.{u}) (nerveMap taut.{u}) := by
  refine ⟨rfl, fun e _ he => ?_⟩
  obtain ⟨c, c', g, rfl⟩ := ComposableArrows.mk₁_surjective e
  exact (congrArg (IsCoCartesianEdge (nerveMap proj.{u})) (nerveMap_app_mk₁ taut.{u} g)).mpr
    (isCoCartesianEdge_taut_map g he)

/-- The active morphism from `[1]` to `[a + 2]`: it sends `0` to the least and `1` to the
greatest element. -/
def ends (X : DeltaN.{u} 1) : DeltaN.corolla.{u} 1 ⟶ (DeltaN.barOverObj X).left :=
  fun _ => SimplexCategory.mkOfLe 0 (Fin.last _) (Fin.zero_le _)

/-- The active morphisms from `[1]` are compatible with the maps of the bar construction. -/
theorem ends_comp {X Y : DeltaN.{u} 1} (f : X ⟶ Y) :
    ends X ≫ (DeltaN.barOver.map f).left = ends Y := by
  funext k
  obtain rfl : k = 0 := Subsingleton.elim _ _
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))
  fin_cases i
  · exact DeltaN.barFun_zero (f 0).toOrderHom
  · exact DeltaN.barFun_last (f 0).toOrderHom

/-- The functor from the opposite of `Δ` that sends `[a]` to the active morphism from `[1]` to
the value `[a + 2]` of the bar construction. -/
def pushed : (DeltaN.{u} 1)ᵒᵖ ⥤ ActArrow.{u} where
  obj X := ⟨DeltaN.corolla 1, (DeltaN.barOverObj X.unop).left, ends X.unop,
    (DeltaN.barOverObj X.unop).hom, fun _ => ⟨rfl, rfl⟩,
    fun _ => DeltaN.isCellularMap_barCell _⟩
  map f := ⟨(𝟙 _, (DeltaN.barOver.map f.unop).left),
    (ends_comp f.unop).trans (Category.id_comp _).symm, Over.w _⟩
  map_id X := Subtype.ext (Prod.ext rfl
    (congrArg (fun g : DeltaN.barOver.obj X.unop ⟶ DeltaN.barOver.obj X.unop => g.left)
      (DeltaN.barOver.map_id X.unop)))
  map_comp f g := Subtype.ext (Prod.ext (Category.id_comp _).symm
    (congrArg (fun h : DeltaN.barOver.obj _ ⟶ DeltaN.barOver.obj _ => h.left)
      (DeltaN.barOver.map_comp g.unop f.unop)))

/-- The natural transformation from the identities of the values of the bar construction to
the active morphisms from `[1]`. -/
def push : DeltaN.bar.{u}.op ⋙ taut ⟶ pushed where
  app X := ⟨(ends X.unop, 𝟙 _), rfl, Category.id_comp _⟩
  naturality _ _ f := Subtype.ext (Prod.ext
    ((ends_comp f.unop).trans (Category.id_comp _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm))

/-- The map of the natural transformation to the active morphisms from `[1]` is an active
pushforward. -/
theorem isActivePushforward_nerveHomotopy_push :
    IsActivePushforward (nerveMap proj.{u}) (nerveHomotopy push.{u}) := by
  intro k
  obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective k
  rw [component_nerveHomotopy push X]
  refine ⟨(isCoCartesianEdge_nerveMap_mk₁_iff proj (push.app X)).2 ?_, ?_⟩
  · intro z g w hw
    have hw' : w.unop ≫ ends X.unop = g.1.1 := congrArg Quiver.Hom.unop hw
    refine ⟨⟨(w.unop, g.1.2), (g.2.1.trans (Category.comp_id _)).trans hw'.symm, g.2.2⟩,
      ⟨rfl, Subtype.ext (Prod.ext hw' (Category.comp_id _))⟩, ?_⟩
    rintro ⟨⟨φ, k'⟩, h1, h2⟩ ⟨hφ, hk⟩
    exact Subtype.ext (Prod.ext (congrArg Quiver.Hom.unop hφ)
      ((Category.comp_id k').symm.trans (congrArg (fun t => t.1.2) hk)))
  · exact (congrArg NDelta.IsActiveEdge (nerveMap_app_mk₁ proj.{u} (push.app X))).mpr
      (fun _ => ⟨rfl, rfl⟩)

/-- The simplicial object of the active morphisms from `[1]` to the values of the bar
construction, as a map to the fibre over `[1]`. -/
noncomputable def pushedFibre :
    NDelta.{u} 1 ⟶ (deltaUnderlying 1 (nerveMap proj.{u}) : SSet.{u}) :=
  Subcomplex.lift (nerveMap pushed) (range_le_fibre _ _ _
    (nerveMap_const (J := (DeltaN.{u} 1)ᵒᵖ) (op (DeltaN.corolla 1))))

/-- The simplicial object of the active morphisms from `[1]` to the values of the bar
construction has no cocone in the fibre over `[1]`: no map from the cylinder restricts to it
over the vertex `0` and is constant over the vertex `1`. -/
theorem not_exists_cocone_pushedFibre
    (h : NDelta.{u} 1 ⊗ Δ[1] ⟶ (deltaUnderlying 1 (nerveMap proj.{u}) : SSet.{u}))
    (x : (deltaUnderlying 1 (nerveMap proj.{u}) : SSet.{u}) _⦋0⦌)
    (hh : ι₀ ≫ h = pushedFibre) (hx : ι₁ ≫ h = const x) : False := by
  obtain ⟨xo, θ, hθ⟩ := exists_cocone_of_fibre proj pushed (op (DeltaN.corolla 1)) h x
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ (fibre _ _).ι) hh)) hx
  obtain ⟨src, mid, act, cell, hact, hcell⟩ := xo
  let X0 : DeltaN.{u} 1 := DeltaN.of fun _ => ⦋0⦌
  let X1 : DeltaN.{u} 1 := DeltaN.of fun _ => ⦋1⦌
  obtain ⟨e0, he0⟩ := hθ (op X0)
  obtain rfl : DeltaN.corolla 1 = src := congrArg unop e0
  have t1 : (θ.app (op X0)).1.1 = 𝟙 _ :=
    congrArg Quiver.Hom.unop (he0.trans (eqToHom_refl _ e0))
  let dd : Fin 2 → (X0 ⟶ X1) := fun i _ => SimplexCategory.δ i
  have n2 : ∀ i, (θ.app (op X0)).1.2 ≫ (DeltaN.barOver.map (dd i)).left =
      (θ.app (op X1)).1.2 := fun i =>
    congrArg (fun t => t.1.2) ((θ.naturality (dd i).op).trans (Category.comp_id _))
  have key : ∀ y, (DeltaN.barMap (SimplexCategory.δ (0 : Fin 2))).toOrderHom
      (((θ.app (op X0)).1.2 0).toOrderHom y) =
        (DeltaN.barMap (SimplexCategory.δ (1 : Fin 2))).toOrderHom
          (((θ.app (op X0)).1.2 0).toOrderHom y) := fun y =>
    congrArg (fun f : mid ⟶ (DeltaN.barOverObj X1).left => (f 0).toOrderHom y)
      ((n2 0).trans (n2 1).symm)
  have hcell' : ∀ y, (DeltaN.barCell ⦋0⦌).toOrderHom (((θ.app (op X0)).1.2 0).toOrderHom y) =
      (cell 0).toOrderHom y := fun y =>
    congrArg (fun f : mid ⟶ DeltaN.of DeltaN.two => (f 0).toOrderHom y) (θ.app (op X0)).2.2
  have hact' : ∀ z, ((θ.app (op X0)).1.2 0).toOrderHom ((act 0).toOrderHom z) =
      (ends X0 0).toOrderHom z := fun z =>
    congrArg (fun f : DeltaN.corolla 1 ⟶ (DeltaN.barOverObj X0).left => (f 0).toOrderHom z)
      ((θ.app (op X0)).2.1.trans ((congrArg (· ≫ ends X0) t1).trans (Category.id_comp _)))
  obtain ⟨y, hy⟩ := (hcell 0).exists_eq_one (a₀ := (act 0).toOrderHom 0)
    (a₁ := (act 0).toOrderHom 1)
    ((hcell' _).symm.trans ((congrArg (DeltaN.barCell ⦋0⦌).toOrderHom (hact' 0)).trans rfl))
    ((hcell' _).symm.trans ((congrArg (DeltaN.barCell ⦋0⦌).toOrderHom (hact' 1)).trans rfl))
  have hy' := (hcell' y).trans hy
  have hv : ∀ v : Fin 3, (DeltaN.barCell ⦋0⦌).toOrderHom v = 1 → v = 1 := by decide
  have k := key y
  rw [hv _ hy'] at k
  exact absurd k (by decide)

/-- The functor keeping the source of an active morphism into a cellular object over `[2]`
does not have good relative tensor products: the simplicial object of the active morphisms
from `[1]` to the values of the bar construction, an active pushforward of the bar
construction of the algebra of the identities, has no cocone in the fibre over `[1]`. -/
theorem not_hasGoodRelativeTensorProducts_nerveMap_proj :
    ¬ HasGoodRelativeTensorProducts (nerveMap proj.{u}) := by
  intro hgood
  obtain ⟨⟨h, x, hh, hx, -⟩, -⟩ := hgood.2 (nerveMap taut) pushedFibre (nerveHomotopy push)
    isDeltaAlg_nerveMap_taut isActivePushforward_nerveHomotopy_push (ι₀_nerveHomotopy push)
    (ι₁_nerveHomotopy push)
  exact not_exists_cocone_pushedFibre h x hh hx

end ActArrow

end InfinityCat
