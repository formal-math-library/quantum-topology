/-
The quantum representation of a bordered surface is that of the capped surface with marked points.
-/
import Canon.Lemmas.FurtherNotions.Proofs.CappedBoundary.Relations
import Canon.Lemmas.QuantumRep.BoundaryTwist
import Canon.Lemmas.StableMappingClass.Bridge.CollarStraightening

/-!
# Coloured boundary circles and coloured marked points

Let a compact oriented surface with coloured boundary circles and coloured marked points be capped
with discs, and let the centres of the discs be marked points with the colours of the circles.  The
inclusion of the surface in the closed surface induces an isomorphism of operator spaces, and it
carries the quantum representation of a mapping class of the bordered surface to that of its
extension by the identity of the discs.

## Main results

* `FurtherNotions.CappedBoundary.exists_operatorEquiv`: the isomorphism of operator spaces.
* `FurtherNotions.CappedBoundary.apply_rep_eq`: the quantum representations correspond.
* `FurtherNotions.CappedBoundary.exists_extension_apply_rep_eq`: the same for every mapping class.
-/

open Set Function Metric Topology
open scoped Manifold ContDiff
open QuantumRep StableMappingClass

noncomputable section

namespace FurtherNotions.CappedBoundary

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [CompactSpace S]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [T2Space X]
  [IsManifold (𝓡 2) ∞ X] {n : ℕ} (κ : Capping S X n) {C : Set S}
  {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation (𝓡 2) X}

/-- **The operator spaces.**  Let no marked point of a bordered surface lie in the planes about the
discs of a capping.  The inclusion in the capped surface induces an isomorphism from the operator
space with coloured boundary circles and marked points to the operator space of the closed surface,
whose further marked points, the centres of the discs, have the colours of the circles.  It sends
the class of a framed link to the class of the same framed link in the closed surface. -/
theorem exists_operatorEquiv (hκ : o.Preserves o' κ.map) (hCf : C.Finite)
    (hC : ∀ x ∈ C, ∀ i, κ.map x ∉ range (κ.disc i)) {g : ℕ}
    (hX : Surface.IsOfType X g 0 0) (A : ℂˣ) {c : ConnectedComponents ((𝓡∂ 2).boundary S) → ℕ}
    {d₀ : S → ℕ} (c' : ConnectedComponents ((𝓡 2).boundary X) → ℕ) {d : X → ℕ}
    {σ : ConnectedComponents ((𝓡∂ 2).boundary S) ≃ Fin n}
    (hσ : ∀ b, κ.map '' (Subtype.val '' (ConnectedComponents.mk ⁻¹' {b})) =
      κ.disc (σ b) '' sphere 0 1) (hd : ∀ b, d (κ.disc (σ b) 0) = c b)
    (hd₀ : ∀ x ∈ C, d (κ.map x) = d₀ x) :
    ∃ E : OperatorSpace o C A c d₀ ≃ₗ[ℂ] OperatorSpace o' (cappedPoints κ C) A c' d,
      ∀ L L', shadow L' = Prod.map κ.map id '' shadow L →
        E (OperatorSpace.mk o C A c d₀ L) = OperatorSpace.mk o' (cappedPoints κ C) A c' d L' := by
  obtain ⟨h, hi, ho⟩ := capMap_spec κ C hκ
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hb⟩ :=
    exists_inverse_embedding κ hκ (hCf.isClosed.closure_eq.symm ▸ hC) A
  refine ⟨Submodule.Quotient.equiv _ _ (LinearEquiv.ofBijective _ hb)
    (map_relations κ hκ hCf hC hX A c' hσ hd hd₀), fun L L' hL =>
      congrArg Submodule.Quotient.mk ?_⟩
  refine Skein.SkeinModule.map_mk_of_coe_eq h hi ho
    ((Subtype.val_injective.prodMap injective_id).image_injective ?_)
  rw [← Skein.FramedLink.coe_map h hi ho]
  exact hL.trans (shadow_map_capMap κ hκ L).symm

/-- **The quantum representations.**  Let `F` be a diffeomorphism of the capped surface which
extends the diffeomorphism `f` of the bordered surface, and let them keep the colours of the marked
points.  The isomorphism of operator spaces carries the quantum representation of the class of `f`
to that of the class of `F`. -/
theorem apply_rep_eq (hκ : o.Preserves o' κ.map) {A : ℂˣ}
    {c : ConnectedComponents ((𝓡∂ 2).boundary S) → ℕ} {d₀ : S → ℕ}
    {c' : ConnectedComponents ((𝓡 2).boundary X) → ℕ} {d : X → ℕ}
    {E : OperatorSpace o C A c d₀ ≃ₗ[ℂ] OperatorSpace o' (cappedPoints κ C) A c' d}
    (hE : ∀ L L', shadow L' = Prod.map κ.map id '' shadow L →
      E (OperatorSpace.mk o C A c d₀ L) = OperatorSpace.mk o' (cappedPoints κ C) A c' d L')
    {f : Surface.diffeoGroup o C} {F : Surface.diffeoGroup o' (cappedPoints κ C)}
    (hF : ∀ x, (F : X ≃ₜ X) (κ.map x) = κ.map ((f : S ≃ₜ S) x))
    (hd₀ : PreservesColours d₀ (QuotientGroup.mk f : Surface.Mod o C))
    (hd : PreservesColours d (QuotientGroup.mk F : Surface.Mod o' (cappedPoints κ C)))
    (x : OperatorSpace o C A c d₀) :
    E (rep o C A c d₀ (QuotientGroup.mk f) hd₀ x) =
      rep o' (cappedPoints κ C) A c' d (QuotientGroup.mk F) hd (E x) := by
  have h := LinearMap.ext_on_range (span_range_operatorSpace_mk o C A c d₀)
    (f := E.toLinearMap ∘ₗ (rep o C A c d₀ (QuotientGroup.mk f) hd₀).toLinearMap)
    (g := (rep o' (cappedPoints κ C) A c' d (QuotientGroup.mk F) hd).toLinearMap ∘ₗ E.toLinearMap)
    fun L => ?_
  · exact LinearMap.congr_fun h x
  · obtain ⟨L', hL'⟩ := exists_shadow_eq_image f.2 L
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [rep_mk_of_shadow _ f rfl hL', hE _ _ (shadow_map_capMap κ hκ L),
      hE _ _ (shadow_map_capMap κ hκ L'), rep_mk_of_shadow hd F rfl]
    rw [shadow_map_capMap κ hκ, shadow_map_capMap κ hκ, hL', image_image, image_image]
    exact image_congr fun q _ => Prod.ext (hF q.1).symm rfl

omit [T2Space S] in
/-- A diffeomorphism of the bordered surface which is the identity near the boundary and preserves
the marked points extends by the identity of the discs. -/
theorem exists_extension (hκ : o.Preserves o' κ.map) {f : Surface.diffeoGroup o C}
    (hf : (f : S ≃ₜ S) ∈ nearFixing o) :
    ∃ F : Surface.diffeoGroup o' (cappedPoints κ C),
      (∀ x, (F : X ≃ₜ X) (κ.map x) = κ.map ((f : S ≃ₜ S) x)) ∧
      ∀ y ∉ range κ.map, (F : X ≃ₜ X) y = y := by
  let F := extendHom κ.contMDiff_map κ.injective_map κ.bijective_mfderiv_map hκ ⟨f, hf⟩
  have hF : ∀ y ∉ range κ.map, (F : X ≃ₜ X) y = y := fun y hy => extendMap_of_notMem _ _ hy
  have hFκ : ∀ x, (F : X ≃ₜ X) (κ.map x) = κ.map ((f : S ≃ₜ S) x) := fun x =>
    extendMap_apply κ.injective_map _ x
  refine ⟨⟨F, F.2.1, ?_⟩, hFκ, hF⟩
  show (F : X ≃ₜ X) '' cappedPoints κ C = cappedPoints κ C
  rw [cappedPoints, image_union]
  refine congrArg₂ _ ((image_congr fun p hp => hF p fun ⟨x, hx⟩ =>
    map_notMem_centres κ x (hx ▸ hp)).trans (image_id _)) ?_
  rw [image_image, image_congr fun x _ => hFκ x, ← image_image κ.map]
  exact congrArg (image κ.map) f.2.2

/-- Every mapping class of a bordered surface with marked points in its interior has a
representative which is the identity near the boundary. -/
theorem exists_mem_nearFixing_mk_eq_of_isClosed {S : Type} [TopologicalSpace S] [T2Space S]
    [CompactSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    {o : Manifold.Orientation (𝓡∂ 2) S} {C : Set S} (hC : IsClosed C)
    (hCb : ∀ b ∈ (𝓡∂ 2).boundary S, b ∉ C) (φ : Surface.Mod o C) :
    ∃ f : Surface.diffeoGroup o C, (f : S ≃ₜ S) ∈ nearFixing o ∧ QuotientGroup.mk f = φ := by
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
  obtain ⟨R, hR, hR0, hRC, hf⟩ :=
    exists_isotopy_mul_mem_nearFixing ⟨f, f.2.1, image_empty _⟩ hC hCb
  have hRm : ∀ t, (R t : S ≃ₜ S) ∈ Surface.diffeoGroup o C := fun t =>
    ⟨(R t).2.1, (image_congr (hRC t)).trans (image_id _)⟩
  refine ⟨⟨R 1, hRm 1⟩ * f, hf, (Surface.Mod.mk_eq_mk_iff.2 ?_).symm⟩
  refine ⟨fun t => (R t : S ≃ₜ S) * f, fun t => mul_mem (hRm t) f.2,
    hR.comp (contMDiff_fst.prodMk ((Surface.contMDiff_of_mem_diffeoGroup f.2).comp
      contMDiff_snd)), ?_, rfl⟩
  simp only [hR0]
  exact one_mul _

/-- Every mapping class of the bordered surface has a representative with an extension by the
identity of the discs, and the isomorphism of operator spaces carries the quantum representation of
the class to that of the extension. -/
theorem exists_extension_apply_rep_eq {S : Type} [TopologicalSpace S] [T2Space S] [CompactSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] (κ : Capping S X n)
    {o : Manifold.Orientation (𝓡∂ 2) S} (hκ : o.Preserves o' κ.map) {C : Set S} (hCf : C.Finite)
    (hCb : ∀ b ∈ (𝓡∂ 2).boundary S, b ∉ C) {A : ℂˣ}
    {c : ConnectedComponents ((𝓡∂ 2).boundary S) → ℕ} {d₀ : S → ℕ}
    {c' : ConnectedComponents ((𝓡 2).boundary X) → ℕ} {d : X → ℕ}
    (hd₀ : ∀ x ∈ C, d (κ.map x) = d₀ x)
    {E : OperatorSpace o C A c d₀ ≃ₗ[ℂ] OperatorSpace o' (cappedPoints κ C) A c' d}
    (hE : ∀ L L', shadow L' = Prod.map κ.map id '' shadow L →
      E (OperatorSpace.mk o C A c d₀ L) = OperatorSpace.mk o' (cappedPoints κ C) A c' d L')
    {φ : Surface.Mod o C} (hφ : PreservesColours d₀ φ) :
    ∃ (f : Surface.diffeoGroup o C) (F : Surface.diffeoGroup o' (cappedPoints κ C))
      (hF : PreservesColours d (QuotientGroup.mk F : Surface.Mod o' (cappedPoints κ C))),
      QuotientGroup.mk f = φ ∧ (∀ x, (F : X ≃ₜ X) (κ.map x) = κ.map ((f : S ≃ₜ S) x)) ∧
      (∀ y ∉ range κ.map, (F : X ≃ₜ X) y = y) ∧
      ∀ x, E (rep o C A c d₀ φ hφ x) =
        rep o' (cappedPoints κ C) A c' d (QuotientGroup.mk F) hF (E x) := by
  obtain ⟨f, hf, rfl⟩ := exists_mem_nearFixing_mk_eq_of_isClosed hCf.isClosed hCb φ
  obtain ⟨F, hF, hF'⟩ := exists_extension κ hκ hf
  have hd := preservesColours_mk_of_isTotallyDisconnected (d := d)
    (finite_cappedPoints κ hCf).isTotallyDisconnected F (by
      rintro p (hp | ⟨x, hx, rfl⟩)
      · exact congrArg d (hF' p fun ⟨x, hx⟩ => map_notMem_centres κ x (hx ▸ hp))
      · rw [hF, hd₀ x hx, hd₀ _ (f.2.2.subset (mem_image_of_mem _ hx))]
        exact hφ f rfl x hx)
  exact ⟨f, F, hd, rfl, hF, hF', apply_rep_eq κ hκ hE hF hφ hd⟩

end FurtherNotions.CappedBoundary
