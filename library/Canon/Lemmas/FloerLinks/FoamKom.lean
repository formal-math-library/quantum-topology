/-
The category of drawn diagrams and chain maps of their foam complexes up to homotopy.
-/
import Canon.Lemmas.FoamCategories.Lasagna.HomologyClasses
import Canon.Lemmas.FoamCategories.Lasagna.IdentityEvent

/-!
# Foam complexes up to homotopy

Chain maps of the foam complexes over symmetric polynomials are composed degree by degree, two of
them are homotopic when they have one quantum degree and differ by a homotopy of that degree, and
the classes form a category.  Taking homology with coefficients in a ring is a functor on it.

## Main definitions

* `FloerLinks.FoamKom.identity`, `FloerLinks.FoamKom.compose`: the identity and composites.
* `FloerLinks.FoamKom.IsHomotopic`: homotopy of chain maps.
* `FloerLinks.FoamKom`: the category, with `FloerLinks.FoamKom.homMk`.
* `FloerLinks.FoamKom.homologyMap`: the map of a class on homology.

## Main results

* `FloerLinks.FoamKom.homologyMap_eq_of_isHomotopic`: homotopic maps agree on homology.
* `FloerLinks.FoamKom.homologyMap_comp`, `FloerLinks.FoamKom.homologyMap_id`: functoriality.
* `FloerLinks.FoamKom.homMk_comp_of_isHomotopyInverse`: homotopy inverses are inverse classes.
-/

open GlFoam FoamCat CategoryTheory TensorProduct
open scoped DirectSum

noncomputable section

namespace FloerLinks

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

/-- A drawn diagram, as an object of the category of foam complexes up to homotopy. -/
@[ext]
structure FoamKom (N : ℕ) where
  /-- The diagram. -/
  diagram : DrawnDiagram

namespace FoamKom

variable {N : ℕ} {D D' D'' D''' : DrawnDiagram} {d d' d'' : ℤ}

/-- The identity chain map. -/
def identity (N : ℕ) (D : DrawnDiagram) : GradedChainMap N D D 0 where
  toFun _ := LinearMap.id
  comm i i' := by rw [LinearMap.comp_id, LinearMap.id_comp]
  shifts i j x hx := by rwa [add_zero]

/-- The composite of two chain maps. -/
def compose (f : GradedChainMap N D D' d) (g : GradedChainMap N D' D'' d') :
    GradedChainMap N D D'' (d + d') where
  toFun i := (g.toFun i).comp (f.toFun i)
  comm i i' := by
    rw [← LinearMap.comp_assoc, g.comm, LinearMap.comp_assoc, f.comm, LinearMap.comp_assoc]
  shifts i j x hx := by
    rw [← add_assoc]
    exact g.shifts i _ _ (f.shifts i j x hx)

/-- Two chain maps are homotopic: they have one quantum degree and differ by a homotopy of that
degree. -/
def IsHomotopic (f : GradedChainMap N D D' d) (g : GradedChainMap N D D' d') : Prop :=
  d = d' ∧ ∃ h : ∀ i i', D.Chain N ℤ i →ₗ[SymPoly N ℤ] D'.Chain N ℤ i',
    (∀ i i', i' + 1 ≠ i → h i i' = 0) ∧
    (∀ i i' j, ∀ x ∈ D.chainPart N ℤ i j, h i i' x ∈ D'.chainPart N ℤ i' (j + d)) ∧
    ∀ i, g.toFun i - f.toFun i =
      (D'.differential N ℤ (i - 1) i).comp (h i (i - 1)) +
        (h (i + 1) i).comp (D.differential N ℤ i (i + 1))

/-- Maps of one degree that are equal in every homological degree are homotopic. -/
theorem isHomotopic_of_eq {f : GradedChainMap N D D' d} {g : GradedChainMap N D D' d'}
    (hd : d = d') (h : ∀ i, f.toFun i = g.toFun i) : IsHomotopic f g :=
  ⟨hd, fun _ _ => 0, fun _ _ _ => rfl, fun _ _ _ _ _ => zero_mem _, fun i => by simp [h i]⟩

theorem IsHomotopic.refl (f : GradedChainMap N D D' d) : IsHomotopic f f :=
  isHomotopic_of_eq rfl fun _ => rfl

theorem IsHomotopic.symm {f : GradedChainMap N D D' d} {g : GradedChainMap N D D' d'}
    (h : IsHomotopic f g) : IsHomotopic g f := by
  obtain ⟨rfl, h, h0, hs, he⟩ := h
  refine ⟨rfl, fun i i' => -h i i', fun i i' hi => by simp [h0 i i' hi],
    fun i i' j x hx => neg_mem (hs i i' j x hx), fun i => ?_⟩
  rw [LinearMap.comp_neg, LinearMap.neg_comp, ← neg_add, ← he, neg_sub]

theorem IsHomotopic.trans {f : GradedChainMap N D D' d} {g : GradedChainMap N D D' d'}
    {e : GradedChainMap N D D' d''} (h : IsHomotopic f g) (h' : IsHomotopic g e) :
    IsHomotopic f e := by
  obtain ⟨rfl, h, h0, hs, he⟩ := h
  obtain ⟨rfl, h', h0', hs', he'⟩ := h'
  refine ⟨rfl, fun i i' => h i i' + h' i i', fun i i' hi => by simp [h0 i i' hi, h0' i i' hi],
    fun i i' j x hx => add_mem (hs i i' j x hx) (hs' i i' j x hx), fun i => ?_⟩
  rw [← sub_add_sub_cancel (e.toFun i) (g.toFun i) (f.toFun i), he, he', LinearMap.comp_add,
    LinearMap.add_comp]
  abel

/-- Homotopic maps followed by one map are homotopic. -/
theorem IsHomotopic.compose_right {f : GradedChainMap N D D' d} {f' : GradedChainMap N D D' d'}
    (h : IsHomotopic f f') (g : GradedChainMap N D' D'' d'') :
    IsHomotopic (compose f g) (compose f' g) := by
  obtain ⟨rfl, h, h0, hs, he⟩ := h
  refine ⟨rfl, fun i i' => (g.toFun i').comp (h i i'), fun i i' hi => by simp [h0 i i' hi],
    fun i i' j x hx => ?_, fun i => ?_⟩
  · rw [← add_assoc]
    exact g.shifts i' _ _ (hs i i' j x hx)
  · show (g.toFun i).comp (f'.toFun i) - (g.toFun i).comp (f.toFun i) = _
    rw [← LinearMap.comp_sub, he, LinearMap.comp_add, ← LinearMap.comp_assoc, ← g.comm,
      LinearMap.comp_assoc, ← LinearMap.comp_assoc _ (h (i + 1) i)]

/-- One map followed by homotopic maps gives homotopic maps. -/
theorem IsHomotopic.compose_left {g : GradedChainMap N D' D'' d'}
    {g' : GradedChainMap N D' D'' d''} (f : GradedChainMap N D D' d) (h : IsHomotopic g g') :
    IsHomotopic (compose f g) (compose f g') := by
  obtain ⟨rfl, h, h0, hs, he⟩ := h
  refine ⟨rfl, fun i i' => (h i i').comp (f.toFun i), fun i i' hi => by simp [h0 i i' hi],
    fun i i' j x hx => ?_, fun i => ?_⟩
  · rw [← add_assoc]
    exact hs i i' _ _ (f.shifts i j x hx)
  · show (g'.toFun i).comp (f.toFun i) - (g.toFun i).comp (f.toFun i) = _
    rw [← LinearMap.sub_comp, he, LinearMap.add_comp, LinearMap.comp_assoc, LinearMap.comp_assoc,
      f.comm, LinearMap.comp_assoc _ _ (h (i + 1) i)]

/-! ## The category -/

/-- A chain map of some quantum degree. -/
abbrev AnyMap (X Y : FoamKom N) : Type := Σ d : ℤ, GradedChainMap N X.diagram Y.diagram d

/-- Chain maps up to homotopy. -/
instance setoid (X Y : FoamKom N) : Setoid (AnyMap X Y) where
  r f g := IsHomotopic f.2 g.2
  iseqv := ⟨fun f => .refl f.2, fun h => h.symm, fun h h' => h.trans h'⟩

instance category : Category (FoamKom N) where
  Hom X Y := Quotient (setoid X Y)
  id X := Quotient.mk _ ⟨0, identity N X.diagram⟩
  comp := Quotient.map₂ (fun f g => ⟨_, compose f.2 g.2⟩)
    fun f _ hf _ g' hg => (hg.compose_left f.2).trans (hf.compose_right g'.2)
  id_comp := by
    rintro X Y ⟨⟨d, f⟩⟩
    exact Quotient.sound (isHomotopic_of_eq (zero_add d) fun i => LinearMap.comp_id _)
  comp_id := by
    rintro X Y ⟨⟨d, f⟩⟩
    exact Quotient.sound (isHomotopic_of_eq (add_zero d) fun i => LinearMap.id_comp _)
  assoc := by
    rintro W X Y Z ⟨⟨d, f⟩⟩ ⟨⟨d', g⟩⟩ ⟨⟨d'', e⟩⟩
    exact Quotient.sound (isHomotopic_of_eq (add_assoc d d' d'')
      fun i => (LinearMap.comp_assoc _ _ _).symm)

/-- The class of a chain map. -/
def homMk {X Y : FoamKom N} (f : GradedChainMap N X.diagram Y.diagram d) : X ⟶ Y :=
  Quotient.mk _ ⟨d, f⟩

/-- Every morphism is the class of a chain map. -/
theorem exists_homMk {X Y : FoamKom N} (φ : X ⟶ Y) :
    ∃ (d : ℤ) (f : GradedChainMap N X.diagram Y.diagram d), homMk f = φ := by
  obtain ⟨⟨d, f⟩, rfl⟩ := Quotient.exists_rep φ
  exact ⟨d, f, rfl⟩

/-- Classes are equal exactly for homotopic maps. -/
theorem homMk_eq_iff {X Y : FoamKom N} {f : GradedChainMap N X.diagram Y.diagram d}
    {g : GradedChainMap N X.diagram Y.diagram d'} : homMk f = homMk g ↔ IsHomotopic f g :=
  ⟨Quotient.exact, fun h => Quotient.sound h⟩

/-- The class of the identity. -/
theorem homMk_identity (X : FoamKom N) : homMk (identity N X.diagram) = 𝟙 X := rfl

/-- The class of a composite. -/
theorem homMk_compose {X Y Z : FoamKom N} (f : GradedChainMap N X.diagram Y.diagram d)
    (g : GradedChainMap N Y.diagram Z.diagram d') :
    homMk (compose f g) = homMk f ≫ homMk g := rfl

/-- Maps inverse up to homotopy have inverse classes. -/
theorem homMk_comp_of_isHomotopyInverse {X Y : FoamKom N}
    {f : GradedChainMap N X.diagram Y.diagram 0} {g : GradedChainMap N Y.diagram X.diagram 0}
    (h : f.IsHomotopyInverse g) : homMk f ≫ homMk g = 𝟙 X ∧ homMk g ≫ homMk f = 𝟙 Y := by
  obtain ⟨⟨h, h0, hs, he⟩, ⟨h', h0', hs', he'⟩⟩ := h
  refine ⟨?_, ?_⟩
  · rw [← homMk_compose, ← homMk_identity, eq_comm, homMk_eq_iff]
    exact ⟨(add_zero 0).symm, h, h0, fun i i' j x hx => by rw [add_zero]; exact hs i i' j x hx, he⟩
  · rw [← homMk_compose, ← homMk_identity, eq_comm, homMk_eq_iff]
    exact ⟨(add_zero 0).symm, h', h0', fun i i' j x hx => by rw [add_zero]; exact hs' i i' j x hx,
      he'⟩

/-! ## Homology -/

variable (k : Type) [CommRing k]

/-- A map of chains at `x₁ = … = x_N = 0` with coefficients in `k`. -/
def special {i i' : ℤ} (φ : D.Chain N ℤ i →ₗ[SymPoly N ℤ] D'.Chain N ℤ i') :
    D.SpecialChain N ℤ k i →ₗ[k] D'.SpecialChain N ℤ k i' :=
  LinearMap.baseChange k ((Submodule.mapQ _ _ φ <| Submodule.map_le_iff_le_comap.1 <| by
    rw [Submodule.map_smul'']
    exact Submodule.smul_mono le_rfl le_top).restrictScalars ℤ)

theorem special_tmul_mk {i i' : ℤ} (φ : D.Chain N ℤ i →ₗ[SymPoly N ℤ] D'.Chain N ℤ i') (a : k)
    (x : D.Chain N ℤ i) : special k φ (a ⊗ₜ[ℤ] Submodule.Quotient.mk x) =
      a ⊗ₜ[ℤ] Submodule.Quotient.mk (φ x) :=
  rfl

theorem special_mem {i i' e : ℤ} {φ : D.Chain N ℤ i →ₗ[SymPoly N ℤ] D'.Chain N ℤ i'}
    (hφ : ∀ j, ∀ x ∈ D.chainPart N ℤ i j, φ x ∈ D'.chainPart N ℤ i' (j + e)) (j : ℤ)
    {x : D.SpecialChain N ℤ k i} (hx : x ∈ D.specialPart N ℤ k i j) :
    special k φ x ∈ D'.specialPart N ℤ k i' (j + e) := by
  rw [DrawnDiagram.specialPart, Submodule.baseChange_eq_span] at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := hx
    exact Submodule.tmul_mem_baseChange_of_mem _ ⟨_, hφ j y hy, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => simpa using Submodule.add_mem _ hx hy
  | smul c x _ hx => simpa using Submodule.smul_mem _ c hx

variable {k}

set_option maxHeartbeats 1000000 in
/-- Homotopic maps agree on homology. -/
theorem homologyMap_eq_of_isHomotopic {f : GradedChainMap N D D' d}
    {g : GradedChainMap N D D' d'} (h : IsHomotopic f g) :
    f.homologyMap k = g.homologyMap k := by
  obtain ⟨rfl, h, -, hs, he⟩ := h
  refine KhR.ext_mk fun i j y => ?_
  rw [GradedChainMap.homologyMap_class, GradedChainMap.homologyMap_class]
  have key : ∀ x : D.SpecialChain N ℤ k i, g.specialMap k i x - f.specialMap k i x =
      D'.specialDifferential N ℤ k (i - 1) i (special k (h i (i - 1)) x) +
        special k (h (i + 1) i) (D.specialDifferential N ℤ k i (i + 1) x) := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x z hx hz =>
      simp only [map_add]
      linear_combination (norm := abel) hx + hz
    | tmul a x =>
      induction x using Submodule.Quotient.induction_on with
      | _ x =>
        rw [GradedChainMap.specialMap_tmul_mk, GradedChainMap.specialMap_tmul_mk,
          ← TensorProduct.tmul_sub, ← Submodule.Quotient.mk_sub,
          ← LinearMap.sub_apply, he i, LinearMap.add_apply, Submodule.Quotient.mk_add,
          TensorProduct.tmul_add]
        rfl
  refine (congrArg _ ((Submodule.Quotient.eq _).2 ?_)).symm
  refine Submodule.mem_comap.2 (Submodule.mem_map.2
    ⟨special k (h i (i - 1)) y.1, special_mem k (hs i (i - 1)) j y.2.1, ?_⟩)
  show _ = g.specialMap k i y.1 - f.specialMap k i y.1
  rw [key, LinearMap.mem_ker.1 y.2.2, map_zero, add_zero]

set_option maxHeartbeats 1000000 in
/-- The map of a composite on homology is the composite. -/
theorem homologyMap_compose (f : GradedChainMap N D D' d) (g : GradedChainMap N D' D'' d') :
    (compose f g).homologyMap k = (g.homologyMap k).comp (f.homologyMap k) :=
  KhR.ext_mk fun i j y => by
    rw [LinearMap.comp_apply, GradedChainMap.homologyMap_class, GradedChainMap.homologyMap_class,
      GradedChainMap.homologyMap_class]
    refine KhR.of_mk_eq (add_assoc j d d').symm _ _ ?_
    show (compose f g).specialMap k i y.1 = g.specialMap k i (f.specialMap k i y.1)
    generalize y.1 = x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x z hx hz => rw [map_add, map_add, map_add, hx, hz]
    | tmul a x =>
      induction x using Submodule.Quotient.induction_on with
      | _ x => rfl

variable (k) in
/-- The map of a class on homology. -/
def homologyMap {X Y : FoamKom N} :
    (X ⟶ Y) → (KhR N k X.diagram →ₗ[k] KhR N k Y.diagram) :=
  Quotient.lift (fun f => f.2.homologyMap k) fun _ _ => homologyMap_eq_of_isHomotopic

/-- The map of the class of a chain map. -/
theorem homologyMap_homMk {X Y : FoamKom N} (f : GradedChainMap N X.diagram Y.diagram d) :
    homologyMap k (homMk f) = f.homologyMap k := rfl

/-- **Homology respects composition.** -/
theorem homologyMap_comp {X Y Z : FoamKom N} (φ : X ⟶ Y) (ψ : Y ⟶ Z) :
    homologyMap k (φ ≫ ψ) = (homologyMap k ψ).comp (homologyMap k φ) := by
  obtain ⟨d, f, rfl⟩ := exists_homMk φ
  obtain ⟨d', g, rfl⟩ := exists_homMk ψ
  exact homologyMap_compose f g

/-- **Homology respects identities.** -/
theorem homologyMap_id (X : FoamKom N) : homologyMap k (𝟙 X) = LinearMap.id :=
  homologyMap_eq_id k _ fun _ => rfl

end FoamKom

end FloerLinks

end
