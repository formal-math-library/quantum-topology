import Canon.Lemmas.Links2.LocalSystem.PathInduction
import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
import Mathlib.Topology.Homotopy.Lifting

/-!
# Local systems on directed open covers

An open cover is a functor `U` from a category `J` to the open sets of `X`. It is directed when,
for every point `x`, the members that contain `x` form a cofiltered category. A local system on it
is a functor `L : Jᵒᵖ ⥤ C` that sends every morphism to an isomorphism. Its stalk at `x` is the
colimit of the values of `L` on the members that contain `x`; each of them is isomorphic to it.

For every object `c` of `C` the morphisms from `c` to the stalks form a covering space of `X`. Its
monodromy gives the parallel transport between the stalks (`existsUnique_transport`).
-/

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

namespace Published2.LocalSystem.Cover

variable {J : Type*} [Category* J] {X : Type*} [TopologicalSpace X] {C : Type*} [Category* C]

/-- The full subcategory of the members of the cover `U` that contain the point `x`. -/
abbrev Around (U : J ⥤ Opens X) (x : X) : Type _ :=
  ObjectProperty.FullSubcategory fun j : J => x ∈ U.obj j

/-- The values of `L` on the members of the cover `U` that contain the point `x`. -/
abbrev around (U : J ⥤ Opens X) (L : Jᵒᵖ ⥤ C) (x : X) : (Around U x)ᵒᵖ ⥤ C :=
  (ObjectProperty.ι _).op ⋙ L

variable (U : J ⥤ Opens X) (L : Jᵒᵖ ⥤ C) [∀ x : X, IsCofiltered (Around U x)]
  [∀ {i j : Jᵒᵖ} (f : i ⟶ j), IsIso (L.map f)]

instance (x : X) : IsFiltered.IsEventuallyConstant (around U L x) where
  exists_isEventuallyConstantFrom :=
    ⟨op (IsCofiltered.nonempty (C := Around U x)).some,
      fun _ _ => inferInstanceAs (IsIso (L.map _))⟩

/-- The stalk at `x` of the local system `L` on the directed cover `U`: the colimit of the values
of `L` on the members of `U` that contain `x`. -/
def stalk (x : X) : C :=
  colimit (around U L x)

/-- The isomorphism from the value of `L` on a member of the cover that contains `x` to the stalk
of `L` at `x`. -/
def toStalk (j : J) (x : X) (hx : x ∈ U.obj j) : L.obj (op j) ⟶ stalk U L x :=
  colimit.ι (around U L x) (op ⟨j, hx⟩)

instance (j : J) (x : X) (hx : x ∈ U.obj j) : IsIso (toStalk U L j x hx) := by
  have h : (around U L x).IsEventuallyConstantFrom (op ⟨j, hx⟩) :=
    fun _ _ => inferInstanceAs (IsIso (L.map _))
  exact h.isIso_ι_of_isColimit (colimit.isColimit (around U L x))

/-- The maps to the stalk are compatible with the restriction maps of `L`. -/
lemma map_toStalk {i j : J} (f : i ⟶ j) (x : X) (hx : x ∈ U.obj i) :
    L.map f.op ≫ toStalk U L i x hx = toStalk U L j x ((U.map f).le hx) :=
  colimit.w (around U L x)
    (Quiver.Hom.op (X := (⟨i, hx⟩ : Around U x)) (Y := ⟨j, (U.map f).le hx⟩) ⟨f⟩)

/-- The morphisms from the object `c` to the stalks of `L`. -/
structure HomSpace (c : C) where
  /-- The point of `X`. -/
  base : X
  /-- The morphism to the stalk at this point. -/
  hom : c ⟶ stalk U L base

namespace HomSpace

variable {U L} {c : C}

/-- A morphism to the value of `L` on a member of the cover gives a morphism to the stalk at each
point of this member. -/
def ofHom (j : J) (f : c ⟶ L.obj (op j)) (x : U.obj j) : HomSpace U L c :=
  ⟨x.1, f ≫ toStalk U L j x x.2⟩

/-- The finest topology for which the maps `ofHom j f` are continuous. -/
instance : TopologicalSpace (HomSpace U L c) :=
  ⨆ (j : J) (f : c ⟶ L.obj (op j)), .coinduced (ofHom j f) inferInstance

lemma isOpen_iff {W : Set (HomSpace U L c)} :
    IsOpen W ↔ ∀ (j : J) (f : c ⟶ L.obj (op j)), IsOpen (ofHom j f ⁻¹' W) := by
  simp only [isOpen_iSup_iff, isOpen_coinduced]

lemma continuous_ofHom (j : J) (f : c ⟶ L.obj (op j)) : Continuous (ofHom (U := U) j f) :=
  continuous_def.2 fun _ hW => isOpen_iff.1 hW j f

lemma continuous_base : Continuous (base : HomSpace U L c → X) :=
  continuous_def.2 fun _ hW => isOpen_iff.2 fun _ _ => hW.preimage continuous_subtype_val

/-- The morphisms to the stalks that come from one morphism form an open set. -/
lemma isOpen_range_ofHom (j : J) (f : c ⟶ L.obj (op j)) :
    IsOpen {e : HomSpace U L c | ∃ h, e.hom = f ≫ toStalk U L j e.base h} := by
  refine isOpen_iff.2 fun i g => isOpen_iff_mem_nhds.2 ?_
  rintro ⟨y, hyi⟩ ⟨hyj, h⟩
  change g ≫ toStalk U L i y hyi = f ≫ toStalk U L j y hyj at h
  let k := IsCofiltered.min (⟨i, hyi⟩ : Around U y) ⟨j, hyj⟩
  have a : k.1 ⟶ i := (IsCofiltered.minToLeft (⟨i, hyi⟩ : Around U y) ⟨j, hyj⟩).hom
  have b : k.1 ⟶ j := (IsCofiltered.minToRight (⟨i, hyi⟩ : Around U y) ⟨j, hyj⟩).hom
  have key : g ≫ L.map a.op = f ≫ L.map b.op := by
    rw [← cancel_mono (toStalk U L k.1 y k.2), Category.assoc, Category.assoc, map_toStalk,
      map_toStalk, h]
  filter_upwards [((U.obj k.1).isOpen.preimage continuous_subtype_val).mem_nhds k.2] with z hz
  refine ⟨(U.map b).le hz, ?_⟩
  change g ≫ toStalk U L i z.1 _ = f ≫ toStalk U L j z.1 _
  rw [← map_toStalk U L b z.1 hz, ← map_toStalk U L a z.1 hz, ← Category.assoc, key,
    Category.assoc]

/-- The morphisms from `c` to the stalks of a local system form a covering space. -/
theorem isCoveringMap_base : IsCoveringMap (base : HomSpace U L c → X) := by
  intro x
  obtain ⟨j, hxj⟩ := (IsCofiltered.nonempty (C := Around U x)).some
  refine .to_isEvenlyCovered_preimage (I := WithDiscreteTopology (c ⟶ L.obj (op j)))
    ⟨inferInstance, U.obj j, hxj, (U.obj j).isOpen, (U.obj j).isOpen.preimage continuous_base, ?_⟩
  let e : (base : HomSpace U L c → X) ⁻¹' U.obj j ≃ₜ
      U.obj j × WithDiscreteTopology (c ⟶ L.obj (op j)) :=
    { toFun := fun e => (⟨e.1.base, e.2⟩,
        .toTopology ⊥ (e.1.hom ≫ inv (toStalk U L j e.1.base e.2)))
      invFun := fun p => ⟨ofHom j p.2.ofTopology p.1, p.1.2⟩
      left_inv := by
        rintro ⟨⟨y, g⟩, hy⟩
        exact Subtype.ext (congrArg (HomSpace.mk y) (by simp))
      right_inv := by
        rintro ⟨⟨y, hy⟩, ⟨a⟩⟩
        exact Prod.ext rfl (congrArg (WithTopology.toTopology ⊥) (by simp [ofHom]))
      continuous_toFun := by
        refine .prodMk ((continuous_base.comp continuous_subtype_val).subtype_mk _)
          (continuous_discrete_rng.2 ?_)
        rintro ⟨f⟩
        convert (isOpen_range_ofHom (U := U) j f).preimage continuous_subtype_val using 1
        ext ⟨⟨y, g⟩, hy⟩
        change WithTopology.toTopology ⊥ (g ≫ inv (toStalk U L j y hy)) = _ ↔
          ∃ h, g = f ≫ toStalk U L j y h
        refine ⟨fun h => ⟨hy, (IsIso.comp_inv_eq _).1 (congrArg WithTopology.ofTopology h)⟩, ?_⟩
        rintro ⟨-, rfl⟩
        exact congrArg (WithTopology.toTopology ⊥) (by simp)
      continuous_invFun := by
        refine Continuous.subtype_mk (continuous_iff_continuousAt.2 ?_) _
        rintro ⟨y, ⟨a⟩⟩
        rw [continuousAt_prod_of_discrete_right]
        exact (continuous_ofHom j a).continuousAt }
  exact ⟨e, fun _ => rfl⟩

/-- The morphism from `c` to the stalk at `x` given by a point over `x`. -/
def fibre {x : X} (e : (base : HomSpace U L c → X) ⁻¹' {x}) : c ⟶ stalk U L x :=
  e.1.hom ≫ eqToHom (congrArg (stalk U L) e.2)

/-- The monodromy along a homotopy class of paths, on the morphisms from `c` to the stalks. -/
def move {x y : X} (γ : Path.Homotopic.Quotient x y) (f : c ⟶ stalk U L x) : c ⟶ stalk U L y :=
  fibre (isCoveringMap_base.monodromy γ ⟨⟨x, f⟩, rfl⟩)

lemma monodromy_eq {x y : X} (γ : Path.Homotopic.Quotient x y) (f : c ⟶ stalk U L x) :
    isCoveringMap_base.monodromy γ ⟨⟨x, f⟩, rfl⟩ = ⟨⟨y, move γ f⟩, rfl⟩ := by
  rw [move]
  generalize isCoveringMap_base.monodromy γ ⟨⟨x, f⟩, rfl⟩ = e
  obtain ⟨⟨z, g⟩, hz⟩ := e
  obtain rfl : z = y := hz
  simp [fibre]

/-- The end of a lifted path is the image of its start. -/
lemma move_mk_eq {x y : X} (γ : Path x y) (Γ : C(unitInterval, HomSpace U L c))
    (hΓ : ∀ t, (Γ t).base = γ t) (f : c ⟶ stalk U L x) (h₀ : Γ 0 = ⟨x, f⟩) (g : c ⟶ stalk U L y)
    (h₁ : Γ 1 = ⟨y, g⟩) : move (.mk γ) f = g := by
  have h : Γ = isCoveringMap_base.liftPath γ ⟨x, f⟩ γ.source :=
    (isCoveringMap_base.eq_liftPath_iff' γ.source).2 ⟨funext hΓ, h₀⟩
  have h' : isCoveringMap_base.monodromy (.mk γ) ⟨⟨x, f⟩, rfl⟩ = ⟨⟨y, g⟩, rfl⟩ :=
    Subtype.ext ((congrArg (· 1) h).symm.trans h₁)
  rw [move, h']
  simp [fibre]

lemma exists_lift {x y : X} (γ : Path x y) (f : c ⟶ stalk U L x) :
    ∃ Γ : C(unitInterval, HomSpace U L c), (∀ t, (Γ t).base = γ t) ∧ Γ 0 = ⟨x, f⟩ ∧
      Γ 1 = ⟨y, move (.mk γ) f⟩ := by
  let Γ := isCoveringMap_base.liftPath (γ : C(unitInterval, X)) (⟨x, f⟩ : HomSpace U L c) γ.source
  exact ⟨Γ, congrFun (isCoveringMap_base.liftPath_lifts
    (γ : C(unitInterval, X)) (⟨x, f⟩ : HomSpace U L c) γ.source),
    isCoveringMap_base.liftPath_zero (γ : C(unitInterval, X)) _ γ.source,
    congrArg Subtype.val (monodromy_eq (.mk γ) f)⟩

/-- Composition with a morphism `h : c' ⟶ c` as a continuous map over `X`. -/
def precomp {c' : C} (h : c' ⟶ c) : C(HomSpace U L c, HomSpace U L c') where
  toFun e := ⟨e.base, h ≫ e.hom⟩
  continuous_toFun := continuous_def.2 fun W hW => isOpen_iff.2 fun j f => by
    convert isOpen_iff.1 hW j (h ≫ f) using 1
    ext z
    simp [ofHom]

lemma move_comp {c' : C} (h : c' ⟶ c) {x y : X} (γ : Path.Homotopic.Quotient x y)
    (f : c ⟶ stalk U L x) : move γ (h ≫ f) = h ≫ move γ f := by
  obtain ⟨γ⟩ := γ
  obtain ⟨Γ, hΓ, h₀, h₁⟩ := exists_lift γ f
  exact move_mk_eq γ ((precomp h).comp Γ) hΓ _ (congrArg (precomp h) h₀) _
    (congrArg (precomp h) h₁)

lemma move_trans {x y z : X} (γ : Path.Homotopic.Quotient x y) (δ : Path.Homotopic.Quotient y z)
    (f : c ⟶ stalk U L x) : move (γ.trans δ) f = move δ (move γ f) := by
  rw [move, isCoveringMap_base.monodromy_trans_apply, monodromy_eq]
  rfl

/-- Along a path inside a member of the cover nothing changes. -/
lemma move_of_mem {j : J} {x y : X} (hx : x ∈ U.obj j) (hy : y ∈ U.obj j) (γ : Path x y)
    (hγ : ∀ t, γ t ∈ U.obj j) (f : c ⟶ L.obj (op j)) :
    move (.mk γ) (f ≫ toStalk U L j x hx) = f ≫ toStalk U L j y hy :=
  move_mk_eq γ
    ⟨fun t => ofHom j f ⟨γ t, hγ t⟩, (continuous_ofHom j f).comp (γ.continuous.subtype_mk hγ)⟩
    (fun _ => rfl) _
    (congrArg (ofHom j f) (Subtype.ext γ.source : (⟨γ 0, hγ 0⟩ : U.obj j) = ⟨x, hx⟩)) _
    (congrArg (ofHom j f) (Subtype.ext γ.target : (⟨γ 1, hγ 1⟩ : U.obj j) = ⟨y, hy⟩))

end HomSpace

/-- There is exactly one way to assign to the homotopy classes of paths morphisms between the
stalks of a local system which respects composition and which, for a path inside a member of the
cover, is compatible with the isomorphisms from the value of `L` on this member. -/
theorem existsUnique_transport :
    ∃! T : ∀ ⦃x y : X⦄, Path.Homotopic.Quotient x y → (stalk U L x ⟶ stalk U L y),
      (∀ ⦃x y z : X⦄ (γ : Path.Homotopic.Quotient x y) (δ : Path.Homotopic.Quotient y z),
        T (γ.trans δ) = T γ ≫ T δ) ∧
      ∀ ⦃j : J⦄ ⦃x y : X⦄ (hx : x ∈ U.obj j) (hy : y ∈ U.obj j) (γ : Path x y),
        (∀ t, γ t ∈ U.obj j) → toStalk U L j x hx ≫ T (.mk γ) = toStalk U L j y hy := by
  refine ⟨fun x y γ => HomSpace.move γ (𝟙 _), ⟨fun x y z γ δ => ?_, ?_⟩, ?_⟩
  · change HomSpace.move (γ.trans δ) (𝟙 _) = _
    rw [HomSpace.move_trans, ← HomSpace.move_comp, Category.comp_id]
  · intro j x y hx hy γ hγ
    change _ ≫ HomSpace.move (.mk γ) (𝟙 _) = _
    rw [← HomSpace.move_comp, Category.comp_id]
    simpa using HomSpace.move_of_mem hx hy γ hγ (𝟙 (L.obj (op j)))
  · rintro T ⟨hT, hT'⟩
    funext x y γ
    refine pathClass_induction (V := fun j => (U.obj j : Set X)) (fun j => (U.obj j).isOpen)
      (fun x => (IsCofiltered.nonempty (C := Around U x)).elim fun j => ⟨j.1, j.2⟩)
      (P := fun x y γ => T γ = HomSpace.move γ (𝟙 _)) (fun x y z p q hp hq => ?_)
      (fun j x y γ hγ => ?_) γ
    · rw [hT, hp, hq, HomSpace.move_trans, ← HomSpace.move_comp, Category.comp_id]
    · have hx : x ∈ U.obj j := by simpa using hγ 0
      have hy : y ∈ U.obj j := by simpa using hγ 1
      rw [← cancel_epi (toStalk U L j x hx), hT' hx hy γ hγ, ← HomSpace.move_comp,
        Category.comp_id]
      simpa using (HomSpace.move_of_mem hx hy γ hγ (𝟙 (L.obj (op j)))).symm

end Published2.LocalSystem.Cover
