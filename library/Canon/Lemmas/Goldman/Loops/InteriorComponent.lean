/-
The interior of a component of a surface, as a connected surface without boundary.
-/
import Canon.Lemmas.Goldman.Loops.SmoothPush
import Canon.Lemmas.Goldman.Loops.Transfer
import Canon.Lemmas.Manifold.InteriorPath
import Canon.Lemmas.Manifold.ModelTopology
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Manifold.OverVectorSpace
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Skein.BandFamilyOpens

/-!
# The interior of a component

The interior points of a path component of a surface with boundary or corners form a connected
surface without boundary, which is charted over the plane.  Its inclusion is injective, preserves
orientation, and is injective on free homotopy classes of loops, because a homotopy in the surface
can be pushed into the interior.

* `Goldman.interiorComponent J x₀`: the interior points joined to `x₀`.
* `Goldman.componentMap J x₀`: the inclusion of this surface, charted over the plane.
* `Goldman.componentMap_injective_classes`: it is injective on free classes.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Goldman

variable {H : Type*} [TopologicalSpace H] (J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H)
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold J ∞ S]

/-- The interior points of the surface that are joined to `x₀`. -/
def interiorComponent (x₀ : S) : TopologicalSpace.Opens S :=
  have : LocallyPathConnectedSpace S :=
    ChartedSpace.locallyPathConnectedSpace_of_modelWithCorners J S
  ⟨pathComponent x₀ ∩ J.interior S,
    (IsOpen.pathComponent x₀).inter (J.isOpen_interior (M := S) (n := ∞) (by simp))⟩

/-- The interior component consists of the interior points joined to the base point. -/
theorem mem_interiorComponent {x₀ x : S} :
    x ∈ interiorComponent J x₀ ↔ Joined x₀ x ∧ J.IsInteriorPoint x := Iff.rfl

/-- The interior component has no boundary. -/
instance boundarylessManifold_interiorComponent (x₀ : S) :
    BoundarylessManifold J (interiorComponent J x₀) where
  isInteriorPoint' x := (Skein.isInteriorPoint_opens_iff x).2 ((mem_interiorComponent J).1 x.2).2

/-- The interior component of a point, charted over the plane. -/
abbrev ComponentSurface (x₀ : S) : Type _ :=
  Manifold.OverVectorSpace J (interiorComponent J x₀)

/-- The inclusion of the interior component. -/
def componentMap (x₀ : S) : C^∞⟮𝓡 2, ComponentSurface J x₀; J, S⟯ :=
  ⟨Subtype.val ∘ (Manifold.OverVectorSpace.diffeomorph J (interiorComponent J x₀) ∞).symm,
    contMDiff_subtype_val.comp
      (Manifold.OverVectorSpace.diffeomorph J (interiorComponent J x₀) ∞).symm.contMDiff⟩

/-- The inclusion of the interior component is injective. -/
theorem componentMap_injective (x₀ : S) : Function.Injective (componentMap J x₀) :=
  Subtype.val_injective.comp
    (Manifold.OverVectorSpace.diffeomorph J (interiorComponent J x₀) ∞).symm.injective

variable {J}

/-- A map into the interior component lifts to a map into the component surface. -/
def componentLift {X : Type*} [TopologicalSpace X] {x₀ : S} (f : C(X, S))
    (hf : ∀ x, f x ∈ interiorComponent J x₀) : C(X, ComponentSurface J x₀) :=
  ⟨fun x => Manifold.OverVectorSpace.diffeomorph J (interiorComponent J x₀) ∞ ⟨f x, hf x⟩,
    (Manifold.OverVectorSpace.diffeomorph J (interiorComponent J x₀) ∞).continuous.comp
      (f.continuous.subtype_mk hf)⟩

/-- A closed curve in the interior component comes from the component surface. -/
theorem exists_componentMap_comp {x₀ : S} (α : C^∞⟮𝓡 1, Circle; J, S⟯)
    (hα : ∀ z, α z ∈ interiorComponent J x₀) :
    ∃ β : C^∞⟮𝓡 1, Circle; 𝓡 2, ComponentSurface J x₀⟯, (componentMap J x₀).comp β = α := by
  have hsm : ContMDiff (𝓡 1) J ∞ (fun z => (⟨α z, hα z⟩ : interiorComponent J x₀)) :=
    (ContMDiff.subtypeVal_comp_iff _ _).1 α.contMDiff
  refine ⟨⟨_, (Manifold.OverVectorSpace.diffeomorph J (interiorComponent J x₀) ∞).contMDiff.comp
    hsm⟩, ?_⟩
  ext z
  exact congrArg Subtype.val
    ((Manifold.OverVectorSpace.diffeomorph J (interiorComponent J x₀) ∞).symm_apply_apply _)

variable [T2Space S]

/-- The component surface of an interior point is connected by paths. -/
theorem pathConnectedSpace_componentSurface {x₀ : S} (hx₀ : J.IsInteriorPoint x₀) :
    PathConnectedSpace (ComponentSurface J x₀) := by
  have : IsManifold J 1 S := IsManifold.of_le (n := ∞) (by simp)
  have hW : PathConnectedSpace (interiorComponent J x₀) := by
    refine (isPathConnected_iff_pathConnectedSpace
      (F := (interiorComponent J x₀ : Set S))).1 ?_
    refine ⟨x₀, (mem_interiorComponent J).2 ⟨Joined.refl x₀, hx₀⟩, fun {y} hy => ?_⟩
    obtain ⟨⟨q⟩, hyi⟩ := (mem_interiorComponent J).1 hy
    obtain ⟨q', hq'⟩ := Manifold.exists_path_isInteriorPoint hx₀ hyi q
    refine ⟨q', fun t => (mem_interiorComponent J).2 ⟨?_, hq' t⟩⟩
    exact ⟨(q'.truncateOfLE (t₀ := 0) (t₁ := t) t.2.1).cast (q'.extend_zero).symm
      (q'.extend_extends' t).symm⟩
  infer_instance

/-- The orientation of the component surface. -/
def componentOrientation (o : Manifold.Orientation J S) (x₀ : S) :
    Manifold.Orientation (𝓡 2) (ComponentSurface J x₀) :=
  Manifold.OverVectorSpace.orientation (o.restrictOpens (interiorComponent J x₀))

omit [T2Space S] in
/-- The inclusion of the interior component preserves orientation. -/
theorem componentMap_preservesAt (o : Manifold.Orientation J S) (x₀ : S)
    (x : ComponentSurface J x₀) :
    (componentOrientation o x₀).PreservesAt o (componentMap J x₀) x := by
  have : IsManifold J 1 S := IsManifold.of_le (n := ∞) (by simp)
  set Φ := Manifold.OverVectorSpace.diffeomorph J (interiorComponent J x₀) ∞ with hΦ
  obtain ⟨w, rfl⟩ : ∃ w, Φ w = x := ⟨Φ.symm x, Φ.apply_symm_apply x⟩
  refine Manifold.Orientation.PreservesAt.of_comp_right
    (Manifold.OverVectorSpace.preserves_equiv (o.restrictOpens (interiorComponent J x₀)) w) ?_
    ((componentMap J x₀).contMDiff.mdifferentiableAt (by simp))
    (Φ.contMDiff.mdifferentiableAt (by simp))
  have e : (componentMap J x₀ : ComponentSurface J x₀ → S) ∘ Φ = Subtype.val := by
    funext v
    exact congrArg Subtype.val (Φ.symm_apply_apply v)
  rw [e]
  exact o.restrictOpens_preserves (interiorComponent J x₀) w

/-- **The inclusion of the interior component is injective on free classes.** -/
theorem componentMap_injective_classes (o : Manifold.Orientation J S) (x₀ : S) :
    Function.Injective
      (FreeLoopClass.map (⟨componentMap J x₀, (componentMap J x₀).contMDiff.continuous⟩ :
        C(ComponentSurface J x₀, S))) := by
  have hmem : ∀ x, componentMap J x₀ x ∈ interiorComponent J x₀ := fun x => Subtype.prop _
  intro a b
  induction a using Quotient.ind with
  | _ c =>
  induction b using Quotient.ind with
  | _ d =>
  intro hab
  obtain ⟨F⟩ := Quotient.exact hab
  obtain ⟨h, -, -, hK, G, hG⟩ := Manifold.exists_orientedPush o
    (isCompact_range F.continuous (f := F))
  let ι : C(ComponentSurface J x₀, S) :=
    ⟨componentMap J x₀, (componentMap J x₀).contMDiff.continuous⟩
  -- a homotopy through interior points that starts in the component stays in it
  have hstay : ∀ Φ : C(unitInterval × Circle, S), (∀ q, J.IsInteriorPoint (Φ q)) →
      (∀ z, Φ (0, z) ∈ interiorComponent J x₀) → ∀ q, Φ q ∈ interiorComponent J x₀ := by
    rintro Φ hint h0 ⟨t, z⟩
    refine (mem_interiorComponent J).2 ⟨((mem_interiorComponent J).1 (h0 z)).1.trans ?_, hint _⟩
    exact ⟨{ toFun := fun s => Φ (s * t, z)
             continuous_toFun := Φ.continuous.comp (by fun_prop)
             source' := by rw [zero_mul]
             target' := by rw [one_mul] }⟩
  -- the two short homotopies and the pushed one
  let P : C(Circle, S) → C(unitInterval × Circle, S) := fun l =>
    ⟨fun q => G (q.1, l q.2), by fun_prop⟩
  have hP : ∀ l : C(Circle, ComponentSurface J x₀), ∀ q,
      P (ι.comp l) q ∈ interiorComponent J x₀ := fun l =>
    hstay _ (fun q => hG _ _ ((mem_interiorComponent J).1 (hmem (l q.2))).2) fun z => by
      change G (0, ι (l z)) ∈ _
      rw [G.apply_zero]
      exact hmem _
  let Q : C(unitInterval × Circle, S) := ⟨fun q => h (F q), h.contMDiff.continuous.comp F.continuous⟩
  have hQ : ∀ q, Q q ∈ interiorComponent J x₀ :=
    hstay Q (fun q => hK _ (mem_range_self q)) fun z => by
      have e : Q (0, z) = P (ι.comp c) (1, z) := by
        change h (F (0, z)) = G (1, ι (c z))
        rw [F.apply_zero, G.apply_one]
        rfl
      rw [e]
      exact hP c _
  let cut : ∀ (Φ : C(unitInterval × Circle, S)), (∀ q, Φ q ∈ interiorComponent J x₀) →
      unitInterval → C(Circle, ComponentSurface J x₀) := fun Φ hΦ t =>
    (componentLift Φ hΦ).comp ⟨fun z => (t, z), continuous_const.prodMk continuous_id⟩
  have hom : ∀ (Φ : C(unitInterval × Circle, S)) (hΦ : ∀ q, Φ q ∈ interiorComponent J x₀),
      (cut Φ hΦ 0).Homotopic (cut Φ hΦ 1) := fun Φ hΦ =>
    ⟨{ toFun := componentLift Φ hΦ
       continuous_toFun := (componentLift Φ hΦ).continuous
       map_zero_left := fun _ => rfl
       map_one_left := fun _ => rfl }⟩
  have hext : ∀ f g : C(Circle, ComponentSurface J x₀), ι.comp f = ι.comp g → f = g := by
    intro f g e
    ext z
    exact componentMap_injective J x₀ (DFunLike.congr_fun e z)
  have hι : ∀ (Φ : C(unitInterval × Circle, S)) (hΦ : ∀ q, Φ q ∈ interiorComponent J x₀) t z,
      ι (cut Φ hΦ t z) = Φ (t, z) := fun Φ hΦ t z => congrArg Subtype.val
    ((Manifold.OverVectorSpace.diffeomorph J (interiorComponent J x₀) ∞).symm_apply_apply _)
  have e1 : cut (P (ι.comp c)) (hP c) 0 = c := hext _ _ <| by
    ext z
    exact (hι (P (ι.comp c)) (hP c) 0 z).trans (G.apply_zero _)
  have e2 : cut (P (ι.comp c)) (hP c) 1 = cut Q hQ 0 := hext _ _ <| by
    ext z
    refine ((hι (P (ι.comp c)) (hP c) 1 z).trans (G.apply_one _)).trans
      (Eq.trans ?_ (hι Q hQ 0 z).symm)
    exact congrArg h (F.apply_zero z).symm
  have e3 : cut Q hQ 1 = cut (P (ι.comp d)) (hP d) 1 := hext _ _ <| by
    ext z
    refine (hι Q hQ 1 z).trans (Eq.trans ?_ (hι (P (ι.comp d)) (hP d) 1 z).symm)
    exact (congrArg h (F.apply_one z)).trans (G.apply_one _).symm
  have e4 : cut (P (ι.comp d)) (hP d) 0 = d := hext _ _ <| by
    ext z
    exact (hι (P (ι.comp d)) (hP d) 0 z).trans (G.apply_zero _)
  refine Quotient.sound ?_
  have s1 := hom (P (ι.comp c)) (hP c)
  have s2 := hom Q hQ
  have s3 := (hom (P (ι.comp d)) (hP d)).symm
  rw [e1, e2] at s1
  rw [e3] at s2
  rw [e4] at s3
  exact (s1.trans s2).trans s3

end Goldman

end
