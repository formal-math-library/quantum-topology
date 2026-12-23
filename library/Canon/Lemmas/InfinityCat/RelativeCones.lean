import Canon.InfinityCat.Colimit
import Canon.Lemmas.InfinityCat.CoCartesian
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Cones in a simplicial set over a base

For a map `p : X ⟶ S` and a simplicial set `L`, a cone over `S` is a cone on an `L`-indexed
diagram in `X` that lies over one simplex of `S`: a map `(L ⊗ T) ⊗ Δ[1] ⟶ X` with a constant end
`T ⟶ X` lying over the same map `T ⟶ S`.  Cones map to diagrams over `S`; a cone that is initial
over this map is a colimit relative to `p` (Lurie, *Higher topos theory*, Definition 4.3.1.1).

## Main definitions

* `InfinityCat.relativeDiagrams`, `InfinityCat.relativeCones`: the simplicial sets of diagrams
  and of cones over the base, with `InfinityCat.relativeCones.toDiagrams` between them.
* `InfinityCat.relativeCones.cone`, `InfinityCat.relativeCones.apex`: the two parts of a family
  of cones.
* `InfinityCat.relativeCones.coneAt`: the cone of a vertex.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {X S : SSet.{u}} (p : X ⟶ S) (L : SSet.{u})

/-- The diagrams `L ⟶ X` lying over a simplex of `S`. -/
noncomputable abbrev relativeDiagrams : SSet.{u} :=
  pullback ((ihom L).map p) (MonoidalClosed.curry (snd L S))

/-- The cones on diagrams `L ⟶ X` lying over a simplex of `S`. -/
noncomputable abbrev relativeCones : SSet.{u} :=
  pullback (lift ((MonoidalClosed.pre (ι₁ : L ⟶ L ⊗ Δ[1])).app X) ((ihom (L ⊗ Δ[1])).map p))
    (lift (MonoidalClosed.curry (snd L X)) (p ≫ MonoidalClosed.curry (snd (L ⊗ Δ[1]) S)))

/-- The exchange of the last two factors of a cylinder of a family. -/
noncomputable abbrev cylinderSwap (T : SSet.{u}) : (L ⊗ T) ⊗ Δ[1] ⟶ (L ⊗ Δ[1]) ⊗ T :=
  lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _)

/-- The exchange back. -/
noncomputable abbrev cylinderSwapInv (T : SSet.{u}) : (L ⊗ Δ[1]) ⊗ T ⟶ (L ⊗ T) ⊗ Δ[1] :=
  lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _)

theorem cylinderSwapInv_cylinderSwap (T : SSet.{u}) :
    cylinderSwapInv L T ≫ cylinderSwap L T = 𝟙 _ := by
  ext d ⟨⟨l, r⟩, t⟩ <;> rfl

theorem cylinderSwap_cylinderSwapInv (T : SSet.{u}) :
    cylinderSwap L T ≫ cylinderSwapInv L T = 𝟙 _ := by
  ext d ⟨⟨l, t⟩, r⟩ <;> rfl

variable {p L}

/-! ### Diagrams -/

namespace relativeDiagrams

variable {T T' : SSet.{u}}

/-- The diagram of a family of diagrams over the base. -/
noncomputable abbrev diagram (d : T ⟶ relativeDiagrams p L) : L ⊗ T ⟶ X :=
  MonoidalClosed.uncurry (d ≫ pullback.fst _ _)

/-- The map to the base of a family of diagrams over it. -/
noncomputable abbrev base (d : T ⟶ relativeDiagrams p L) : T ⟶ S :=
  d ≫ pullback.snd _ _

theorem diagram_comp (d : T ⟶ relativeDiagrams p L) : diagram d ≫ p = snd L T ≫ base d := by
  rw [← MonoidalClosed.uncurry_natural_right, Category.assoc, pullback.condition,
    ← Category.assoc, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    whiskerLeft_snd]

theorem diagram_natural (f : T' ⟶ T) (d : T ⟶ relativeDiagrams p L) :
    diagram (f ≫ d) = L ◁ f ≫ diagram d := by
  rw [diagram, Category.assoc, MonoidalClosed.uncurry_natural_left]

theorem hom_ext {d d' : T ⟶ relativeDiagrams p L} (h₁ : diagram d = diagram d')
    (h₂ : base d = base d') : d = d' :=
  pullback.hom_ext (MonoidalClosed.uncurry_injective h₁) h₂

theorem exists_hom (a : L ⊗ T ⟶ X) (v : T ⟶ S) (h : a ≫ p = snd L T ≫ v) :
    ∃ d : T ⟶ relativeDiagrams p L, diagram d = a ∧ base d = v := by
  refine ⟨pullback.lift (MonoidalClosed.curry a) v ?_, ?_, pullback.lift_snd _ _ _⟩
  · rw [← MonoidalClosed.curry_natural_right, h, ← MonoidalClosed.curry_natural_left,
      whiskerLeft_snd]
  · rw [diagram, pullback.lift_fst, MonoidalClosed.uncurry_curry]

end relativeDiagrams

/-! ### Cones -/

namespace relativeCones

variable {T T' : SSet.{u}}

/-- The map of a family of cones. -/
noncomputable abbrev cone (c : T ⟶ relativeCones p L) : (L ⊗ T) ⊗ Δ[1] ⟶ X :=
  cylinderSwap L T ≫ MonoidalClosed.uncurry (c ≫ pullback.fst _ _)

/-- The apexes of a family of cones. -/
noncomputable abbrev apex (c : T ⟶ relativeCones p L) : T ⟶ X :=
  c ≫ pullback.snd _ _

theorem cone_natural (f : T' ⟶ T) (c : T ⟶ relativeCones p L) :
    cone (f ≫ c) = (L ◁ f) ▷ Δ[1] ≫ cone c := by
  rw [cone, Category.assoc, MonoidalClosed.uncurry_natural_left, ← Category.assoc,
    ← Category.assoc ((L ◁ f) ▷ Δ[1])]
  rfl

theorem condition₁ (c : T ⟶ relativeCones p L) :
    (c ≫ pullback.fst _ _) ≫ (MonoidalClosed.pre (ι₁ : L ⟶ L ⊗ Δ[1])).app X =
      apex c ≫ MonoidalClosed.curry (snd L X) := by
  have h := (c ≫= pullback.condition) =≫ fst _ _
  simpa only [Category.assoc, lift_fst] using h

theorem condition₂ (c : T ⟶ relativeCones p L) :
    (c ≫ pullback.fst _ _) ≫ (ihom (L ⊗ Δ[1])).map p =
      apex c ≫ p ≫ MonoidalClosed.curry (snd (L ⊗ Δ[1]) S) := by
  have h := (c ≫= pullback.condition) =≫ snd _ _
  simpa only [Category.assoc, lift_snd] using h

theorem ι₁_cone (c : T ⟶ relativeCones p L) : ι₁ ≫ cone c = snd L T ≫ apex c := by
  have h : (ι₁ : L ⊗ T ⟶ (L ⊗ T) ⊗ Δ[1]) ≫ cylinderSwap L T = (ι₁ : L ⟶ L ⊗ Δ[1]) ▷ T := by
    ext d ⟨l, t⟩ <;> rfl
  rw [cone, reassoc_of% h, ← MonoidalClosed.uncurry_pre_app, condition₁,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, whiskerLeft_snd]

theorem cone_comp (c : T ⟶ relativeCones p L) :
    cone c ≫ p = fst _ _ ≫ snd L T ≫ apex c ≫ p := by
  rw [cone, Category.assoc, ← MonoidalClosed.uncurry_natural_right, condition₂,
    ← Category.assoc (apex c), MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    whiskerLeft_snd, lift_snd_assoc, Category.assoc]

theorem hom_ext {c c' : T ⟶ relativeCones p L} (h₁ : cone c = cone c') (h₂ : apex c = apex c') :
    c = c' := by
  refine pullback.hom_ext (MonoidalClosed.uncurry_injective ?_) h₂
  have h := cylinderSwapInv L T ≫= h₁
  rwa [cone, cone, reassoc_of% (cylinderSwapInv_cylinderSwap L T),
    reassoc_of% (cylinderSwapInv_cylinderSwap L T)] at h

theorem exists_hom (G : (L ⊗ T) ⊗ Δ[1] ⟶ X) (e : T ⟶ X) (h₁ : ι₁ ≫ G = snd L T ≫ e)
    (hp : G ≫ p = fst _ _ ≫ snd L T ≫ e ≫ p) :
    ∃ c : T ⟶ relativeCones p L, cone c = G ∧ apex c = e := by
  refine ⟨pullback.lift (MonoidalClosed.curry (cylinderSwapInv L T ≫ G)) e ?_, ?_,
    pullback.lift_snd _ _ _⟩
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · rw [Category.assoc, lift_fst, Category.assoc, lift_fst, MonoidalClosed.curry_pre_app,
        ← MonoidalClosed.curry_natural_left, whiskerLeft_snd, ← h₁]
      refine congrArg MonoidalClosed.curry ?_
      rw [← Category.assoc]
      refine congrArg (· ≫ G) ?_
      ext d ⟨l, t⟩ <;> rfl
    · rw [Category.assoc, lift_snd, Category.assoc, lift_snd, ← MonoidalClosed.curry_natural_right,
        ← Category.assoc e, ← MonoidalClosed.curry_natural_left, whiskerLeft_snd, Category.assoc,
        hp]
      refine congrArg MonoidalClosed.curry ?_
      rw [lift_fst_assoc, lift_snd_assoc]
  · rw [cone, pullback.lift_fst, MonoidalClosed.uncurry_curry,
      reassoc_of% (cylinderSwap_cylinderSwapInv L T)]

variable (p L)

/-- A cone lies over the diagram it starts from. -/
noncomputable def toDiagrams : relativeCones p L ⟶ relativeDiagrams p L :=
  pullback.lift (pullback.fst _ _ ≫ (MonoidalClosed.pre (ι₀ : L ⟶ L ⊗ Δ[1])).app X)
    (pullback.snd _ _ ≫ p) (by
      have h := condition₂ (p := p) (L := L) (𝟙 _)
      simp only [apex, Category.id_comp] at h
      rw [Category.assoc, ← NatTrans.naturality, ← Category.assoc, h, Category.assoc,
        Category.assoc, MonoidalClosed.curry_pre_app, whiskerRight_snd, Category.assoc])

variable {p L}

theorem diagram_comp_toDiagrams (c : T ⟶ relativeCones p L) :
    relativeDiagrams.diagram (c ≫ toDiagrams p L) = ι₀ ≫ cone c := by
  have h : (ι₀ : L ⊗ T ⟶ (L ⊗ T) ⊗ Δ[1]) ≫ cylinderSwap L T = (ι₀ : L ⟶ L ⊗ Δ[1]) ▷ T := by
    ext d ⟨l, t⟩ <;> rfl
  rw [relativeDiagrams.diagram, Category.assoc, toDiagrams, pullback.lift_fst, ← Category.assoc c,
    MonoidalClosed.uncurry_pre_app, cone, reassoc_of% h]

theorem base_comp_toDiagrams (c : T ⟶ relativeCones p L) :
    relativeDiagrams.base (c ≫ toDiagrams p L) = apex c ≫ p := by
  rw [relativeDiagrams.base, Category.assoc, toDiagrams, pullback.lift_snd, Category.assoc]

/-- The cone of a vertex. -/
noncomputable def coneAt (z : (relativeCones p L) _⦋0⦌) : L ⊗ Δ[1] ⟶ X :=
  lift (𝟙 L) (const z) ▷ Δ[1] ≫ cone (𝟙 _)

/-- The apex of a vertex. -/
noncomputable abbrev apexAt (z : (relativeCones p L) _⦋0⦌) : X _⦋0⦌ :=
  (pullback.snd _ _ : relativeCones p L ⟶ X).app _ z

/-- The cone of a vertex of a family of cones. -/
theorem coneAt_app (c : T ⟶ relativeCones p L) (v : T _⦋0⦌) :
    coneAt (c.app _ v) = lift (𝟙 L) (const v) ▷ Δ[1] ≫ cone c := by
  rw [coneAt, show cone c = (L ◁ c) ▷ Δ[1] ≫ cone (𝟙 _) by rw [← cone_natural, Category.comp_id],
    ← comp_whiskerRight_assoc, lift_whiskerLeft, const_comp]

end relativeCones

end InfinityCat
