/-
State sums of triangulated cobordisms with tubes, by relative complexes.
-/
import Canon.Lemmas.Supplements.TuraevViro.TubedTriangulation
import Canon.Lemmas.ShortProofs.TuraevViro.Horizontal.WhiskeredTriangulation
import Canon.Lemmas.StringNet.Weights
import Canon.TuraevViro.Extended.RelativeTriangulation

/-!
# The state sum with tubes from the state sum without

A triangulation of a cobordism with corners whose boundary and orientation are known to be those of
a relative complex is a triangulation with tubes, and the sum over all cells, tubes included, is the
state sum relative to the boundary followed by the operator of the cylinder over the target.

## Main results

* `CobordismTriangulation.toRelativeTriangulation`: the triangulation.
* `CobordismTriangulation.labelledMap_eq`: the vector of a labelled relative complex in terms of the
  contraction of the tetrahedra.
* `CobordismTriangulation.value_toRelativeTriangulation`: the two values agree.

All names are in the namespace `FurtherNotions.TuraevViro`.
-/

noncomputable section

open scoped TensorProduct

namespace FurtherNotions.TuraevViro.CobordismTriangulation

open FurtherNotions _root_.TuraevViro

section Sums

variable {k : Type*} [Field k]

/-- A finite sum in the first factor of a tensor product of maps, between two maps. -/
private theorem comp_map_finsum_comp {σ : Type*} [Finite σ] {A A' B B' X Z : Type*}
    [AddCommGroup A] [Module k A] [AddCommGroup A'] [Module k A'] [AddCommGroup B] [Module k B]
    [AddCommGroup B'] [Module k B'] [AddCommGroup X] [Module k X] [AddCommGroup Z] [Module k Z]
    (E : A' ⊗[k] B' →ₗ[k] Z) (E' : X →ₗ[k] A ⊗[k] B) (G : B →ₗ[k] B') (w : σ → k)
    (F : σ → A →ₗ[k] A') :
    E ∘ₗ TensorProduct.map (∑ᶠ s, w s • F s) G ∘ₗ E' =
      ∑ᶠ s, w s • (E ∘ₗ TensorProduct.map (F s) G ∘ₗ E') := by
  let _ := Fintype.ofFinite σ
  simp only [finsum_eq_sum_of_fintype]
  rw [show TensorProduct.map (∑ s, w s • F s) G = ∑ s, w s • TensorProduct.map (F s) G from
    (map_sum ((TensorProduct.mapBilinear (RingHom.id k) A B A' B').flip G) _ _).trans
      (Finset.sum_congr rfl fun s _ ↦ map_smul _ _ _)]
  refine LinearMap.ext fun x ↦ ?_
  simp

open Classical in
/-- Sums over the labellings of three sets are sums over those of the disjoint union. -/
private theorem toModule_comp_finsum_eq {A B V σ Λ : Type*} [Finite A] [Finite B] [Finite V]
    [Finite σ] {H : Λ → Type*} [∀ l, AddCommMonoid (H l)] [∀ l, Module k (H l)]
    {M M' : Type*} [AddCommGroup M] [Module k M] [AddCommGroup M'] [Module k M'] (c : k)
    (t : (A → σ) → Λ) (a : (A → σ) → k) (b : Λ → (B → σ) → (V → σ) → k)
    (X : ∀ ℓ, M →ₗ[k] H (t ℓ)) (G : ∀ l, (B → σ) → (V → σ) → H l →ₗ[k] M') :
    (c • DirectSum.toModule k Λ M' fun l ↦ ∑ᶠ l', ∑ᶠ κ, b l l' κ • G l l' κ) ∘ₗ
        (∑ᶠ ℓ, a ℓ • (DirectSum.lof k Λ H (t ℓ) ∘ₗ X ℓ)) =
      ∑ᶠ ℓ : A ⊕ B ⊕ V → σ,
        (c * (a (ℓ ∘ Sum.inl) * b (t (ℓ ∘ Sum.inl)) (ℓ ∘ Sum.inr ∘ Sum.inl)
            (ℓ ∘ Sum.inr ∘ Sum.inr))) •
          (G (t (ℓ ∘ Sum.inl)) (ℓ ∘ Sum.inr ∘ Sum.inl) (ℓ ∘ Sum.inr ∘ Sum.inr) ∘ₗ
            X (ℓ ∘ Sum.inl)) := by
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite σ
  simp only [finsum_eq_sum_of_fintype]
  let e : (A ⊕ B ⊕ V → σ) ≃ (A → σ) × (B → σ) × (V → σ) :=
    (Equiv.sumArrowEquivProdArrow A (B ⊕ V) σ).trans
      ((Equiv.refl _).prodCongr (Equiv.sumArrowEquivProdArrow B V σ))
  refine Eq.trans ?_ (Equiv.sum_comp e fun y ↦ (c * (a y.1 * b (t y.1) y.2.1 y.2.2)) •
    (G (t y.1) y.2.1 y.2.2 ∘ₗ X y.1)).symm
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  refine LinearMap.ext fun x ↦ ?_
  simp [DirectSum.toModule_lof, Finset.smul_sum, smul_smul]

end Sums

universe w v u

open BordismB TriangulationB PreAbstractSimplicialComplex ShortProofs.TuraevViroExtended
open CategoryTheory MonoidalCategory Autonomous TensorCat
open StringNet (boundaryWord discWord)

variable {N : ClosedOrientedManifold 1} {reversed : Bool}
  {S S' : BordismB (ClosedOrientedManifold.empty 1) N} {ι : Type} {p : ι → N.carrier}
  {W : TwoBordism S S'} {T : SurfaceTriangulation reversed S p}
  {T' : SurfaceTriangulation reversed S' p} (K : CobordismTriangulation W T T')

/-- The triangulation, its boundary forgotten. -/
def toRelativeTriangulation :
    RelativeTriangulation W T T' K.triangulation.complex {s |
      K.triangulation.IsPositiveOrderingOver (orientBy reversed W.orientation) (Quot.mk _) s} where
  toHomeomorph := K.triangulation.toHomeomorph
  isOriented := ⟨isSmoothlyOrientable_of_triangulation K, rfl⟩
  source := K.relative.source
  target := K.relative.target
  source_strictMono := K.relative.source_strictMono
  target_strictMono := K.relative.target_strictMono
  source_point x hx :=
    ⟨ShortProofs.TuraevViroExtended.map_mem_stdRealization K.relative.source_strictMono.injective
      (fun s hs ↦ K.relative.image_source_mem s hs) hx, K.source_point x hx _⟩
  target_point x hx :=
    ⟨ShortProofs.TuraevViroExtended.map_mem_stdRealization K.relative.target_strictMono.injective
      (fun s hs ↦ K.relative.image_target_mem s hs) hx, K.target_point x hx _⟩
  disc_sides := K.relative.disc_sides
  exists_decomposition := Supplements.Tubes.exists_decomposition_tubedCobordism T' _
    K.relative.target_strictMono.injective fun x hx ↦
      ⟨ShortProofs.TuraevViroExtended.map_mem_stdRealization K.relative.target_strictMono.injective
        (fun s hs ↦ K.relative.image_target_mem s hs) hx, K.target_point x hx _⟩

/-! ### The factors of the cells -/

open Classical in
/-- The factors of the vertices: a vertex of the target, which is inner, has the factor of the
cylinder as well as that of the relative complex. -/
private theorem prod_vertex {k : Type*} [Field k] (d : k) :
    (∏ x : K.toRelativeTriangulation.Vertex,
        if K.toRelativeTriangulation.IsBoundaryVertex x then d else d ^ 2) =
      (d * d) ^ T'.triangulation.numVertices *
        ∏ᶠ x : Fin K.triangulation.numVertices, RelativeComplex.cellFactor k
          (x ∈ Set.range K.relative.source) (x ∈ Set.range K.relative.target) (d * d) d := by
  have h₁ : ∀ x : Fin K.triangulation.numVertices,
      (if K.toRelativeTriangulation.IsBoundaryVertex (Sum.inl x) then d else d ^ 2) =
        RelativeComplex.cellFactor k (x ∈ Set.range K.relative.source)
          (x ∈ Set.range K.relative.target) (d * d) d *
          if x ∈ Set.range K.relative.target then d else 1 := fun x ↦ by
    have hb : K.toRelativeTriangulation.IsBoundaryVertex (Sum.inl x) ↔
      x ∈ Set.range K.relative.source := Iff.rfl
    by_cases h : x ∈ Set.range K.relative.source <;>
      by_cases h' : x ∈ Set.range K.relative.target <;>
        simp [RelativeComplex.cellFactor, hb, h, h', pow_two]
  have ht : (∏ x : Fin K.triangulation.numVertices,
      if x ∈ Set.range K.relative.target then d else 1) = d ^ T'.triangulation.numVertices := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    congr 1
    rw [show (Finset.univ.filter fun x ↦ x ∈ Set.range K.relative.target) =
        Finset.univ.image K.relative.target from by ext; simp,
      Finset.card_image_of_injective _ K.relative.target_strictMono.injective,
      Finset.card_univ, Fintype.card_fin]
  have h₂ : (∏ x : Fin T'.triangulation.numVertices,
      if K.toRelativeTriangulation.IsBoundaryVertex (Sum.inr x) then d else d ^ 2) =
        d ^ T'.triangulation.numVertices := by
    refine (Finset.prod_congr rfl fun x _ ↦ if_pos trivial).trans ((Finset.prod_const d).trans ?_)
    rw [Finset.card_univ, Fintype.card_fin]
  rw [Fintype.prod_sum_type, h₂, finprod_eq_prod_of_fintype, Finset.prod_congr rfl fun x _ ↦ h₁ x,
    Finset.prod_mul_distrib, ht, mul_pow]
  ring

open Classical in
/-- The factors of the edges, `b` on the boundary and `a` inside: an edge of the target, which is
inner, has the square of its factor in the cylinder. -/
private theorem prod_edge {k : Type*} [Field k] {σ : Type*} (a b : σ → k)
    (hab : ∀ i, a i = b i * b i) (ℓ : K.toRelativeTriangulation.Edge → σ) :
    (∏ᶠ e : K.toRelativeTriangulation.Edge,
        if K.toRelativeTriangulation.IsBoundaryEdge e then b (ℓ e) else a (ℓ e)) =
      (∏ᶠ e, RelativeComplex.cellFactor k (e ∈ Set.range K.relative.sourceEdge)
          (e ∈ Set.range K.relative.targetEdge) (a (ℓ (Sum.inl e))) (b (ℓ (Sum.inl e)))) *
        ((∏ᶠ x, a (ℓ (Sum.inr (Sum.inr x)))) *
          ∏ᶠ e, b (ℓ (Sum.inl (K.relative.targetEdge e))) * b (ℓ (Sum.inr (Sum.inl e)))) := by
  have : Finite K.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge := Subtype.finite
  have : Finite T'.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge := Subtype.finite
  let _ := Fintype.ofFinite K.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge
  let _ := Fintype.ofFinite T'.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge
  have ht : (∏ e, if e ∈ Set.range K.relative.targetEdge then b (ℓ (Sum.inl e)) else 1) =
      ∏ e, b (ℓ (Sum.inl (K.relative.targetEdge e))) := by
    have hinj : Function.Injective K.relative.targetEdge := fun e e' h ↦
      Subtype.ext (Prod.ext
        (K.relative.target_strictMono.injective (congrArg (fun a ↦ a.1.1) h))
        (K.relative.target_strictMono.injective (congrArg (fun a ↦ a.1.2) h)))
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one,
      show (Finset.univ.filter fun e ↦ e ∈ Set.range K.relative.targetEdge) =
        Finset.univ.image K.relative.targetEdge from by ext; simp,
      Finset.prod_image (fun a _ b _ h ↦ hinj h)]
  simp only [finprod_eq_prod_of_fintype]
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Finset.prod_mul_distrib, ← ht]
  have h₁ : ∀ e : T'.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge,
      (if K.toRelativeTriangulation.IsBoundaryEdge (Sum.inr (Sum.inl e))
        then b (ℓ (Sum.inr (Sum.inl e))) else a (ℓ (Sum.inr (Sum.inl e)))) =
          b (ℓ (Sum.inr (Sum.inl e))) := fun e ↦ if_pos trivial
  have h₂ : ∀ x : Fin T'.triangulation.numVertices,
      (if K.toRelativeTriangulation.IsBoundaryEdge (Sum.inr (Sum.inr x))
        then b (ℓ (Sum.inr (Sum.inr x))) else a (ℓ (Sum.inr (Sum.inr x)))) =
          a (ℓ (Sum.inr (Sum.inr x))) := fun x ↦ if_neg not_false
  have h₃ : ∀ e : K.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge,
      (if K.toRelativeTriangulation.IsBoundaryEdge (Sum.inl e)
        then b (ℓ (Sum.inl e)) else a (ℓ (Sum.inl e))) =
        RelativeComplex.cellFactor k (e ∈ Set.range K.relative.sourceEdge)
          (e ∈ Set.range K.relative.targetEdge) (a (ℓ (Sum.inl e))) (b (ℓ (Sum.inl e))) *
        if e ∈ Set.range K.relative.targetEdge then b (ℓ (Sum.inl e)) else 1 := fun e ↦ by
    change (if e ∈ Set.range K.relative.sourceEdge
      then b (ℓ (Sum.inl e)) else a (ℓ (Sum.inl e))) = _
    by_cases h : e ∈ Set.range K.relative.sourceEdge <;>
      by_cases h' : e ∈ Set.range K.relative.targetEdge <;>
        simp [RelativeComplex.cellFactor, h, h', hab]
  refine (congr_arg₂ _ ((Finset.prod_congr rfl fun e _ ↦ h₃ e).trans Finset.prod_mul_distrib)
    (congr_arg₂ _ (Finset.prod_congr rfl fun e _ ↦ h₁ e)
      (Finset.prod_congr rfl fun x _ ↦ h₂ x))).trans ?_
  have hring : ∀ x y z t : k, x * y * (z * t) = x * (t * (y * z)) := fun _ _ _ _ ↦ by ring
  exact hring _ _ _ _

/-! ### The state sum -/

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

/-- The vector of a labelled relative complex is the contraction of the tetrahedra on the triangles
and the identity on the discs. -/
theorem labelledMap_eq (Y : ι → Center C)
    (ℓ : K.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge → SimpleClass C) :
    K.relative.labelledMap k Y ℓ =
      (PiTensorProduct.tmulEquivDep k fun f : T'.triangulation.complex.OrdTriangle ⊕ ι ↦
        (𝟙_ C ⟶ discWord (T'.closure.colours Y f) (boundaryWord T'.closure.toMap
          T'.closure.orientation T'.closure.base.1 (fun e ↦ (ℓ (K.relative.targetEdge e)).out)
          f))).toLinearMap ∘ₗ
      TensorProduct.map (K.toRelativeTriangulation.contraction k ℓ)
        (PiTensorProduct.map fun j : ι ↦ Linear.rightComp k (𝟙_ C) ((Y j).1 ◁ eqToHom
          (K.toRelativeTriangulation.boundaryWord_disc (fun e ↦ (ℓ e).out) j))) ∘ₗ
      (PiTensorProduct.tmulEquivDep k fun f : T.triangulation.complex.OrdTriangle ⊕ ι ↦
        (𝟙_ C ⟶ discWord (T.closure.colours Y f) (boundaryWord T.closure.toMap
          T.closure.orientation T.closure.base.1 (fun e ↦ (ℓ (K.relative.sourceEdge e)).out)
          f))).symm.toLinearMap := by
  have : Finite K.triangulation.complex.OrdTriangle := Subtype.finite
  exact (comp_map_finsum_comp _ _ _ _ _).symm

/-- For one labelling the vector of all cells is that of the tetrahedra followed by that of the
prisms and tubes. -/
theorem labelledValue_toRelativeTriangulation (Y : ι → Center C)
    (ℓ : K.toRelativeTriangulation.Edge → SimpleClass C) :
    K.toRelativeTriangulation.labelledValue k Y ℓ =
      labelledCylinder k T'.closure.toMap T'.closure.orientation T'.closure.base
          (T'.closure.colours Y) (fun e ↦ (ℓ (Sum.inl (K.relative.targetEdge e))).out)
          (fun x ↦ (ℓ (Sum.inr (Sum.inr x))).out) (fun e ↦ (ℓ (Sum.inr (Sum.inl e))).out) ∘ₗ
        K.relative.labelledMap k Y (ℓ ∘ Sum.inl) := by
  rw [labelledMap_eq]
  rfl

open Classical in
/-- **The state sum with tubes.**  The sum over all cells of the triangulation with a collar, tubes
included, is the state sum relative to the boundary followed by the operator of the cylinder over
the target. -/
theorem value_toRelativeTriangulation (Y : ι → Center C)
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
    (D : {D : k // TensorCat.IsGlobalDimension k C D}) :
    K.toRelativeTriangulation.value k Y r D = K.value k Y r D := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  have : Finite K.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge := Subtype.finite
  have : Finite T'.triangulation.complex.toPreAbstractSimplicialComplex.OrdEdge := Subtype.finite
  -- the dimensions are the squares of the roots, `dim C` that of `D`
  have hsq : ∀ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out = r.1 i * r.1 i := fun i ↦
    (StringNet.eq_scalarDim_of_smul_id_eq_dim k (r.2.1 i)).symm.trans (pow_two _)
  have hD : (∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ = D.1⁻¹ * D.1⁻¹ := by
    rw [← mul_inv, ← pow_two, D.2]
  have hD' : (PivotalCategoryB.categoryDim k fun i : SimpleClass C ↦ i.out)⁻¹ =
      D.1⁻¹ * D.1⁻¹ := hD
  refine Eq.trans ?_ (toModule_comp_finsum_eq _ (fun ℓ ↦ ℓ ∘ K.relative.targetEdge) _ _ _ _).symm
  refine finsum_congr fun ℓ ↦ ?_
  refine congr_arg₂ _ ?_ ?_
  · refine (congr_arg₂ _ (K.prod_vertex D.1⁻¹)
      (K.prod_edge (fun i ↦ PivotalCategoryB.scalarDim k i.out) r.1 hsq ℓ)).trans ?_
    unfold RelativeComplex.cellWeight
    rw [hD, hD', Nat.card_fin]
    have hring : ∀ x y z t : k, x * y * (z * t) = x * (y * z * t) := fun _ _ _ _ ↦ by ring
    exact hring _ _ _ _
  · rw [labelledValue_toRelativeTriangulation]
    rfl

end FurtherNotions.TuraevViro.CobordismTriangulation
