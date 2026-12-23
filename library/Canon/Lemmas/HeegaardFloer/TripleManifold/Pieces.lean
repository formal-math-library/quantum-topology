/-
The pieces of the four-manifold of a Heegaard triple.
-/
import Canon.Lemmas.HeegaardFloer.TripleManifold.Model.Corner
import Canon.Lemmas.Manifold3.Handlebody
import Canon.Lemmas.TopManifold.BoundaryCollar

/-!
# The pieces of the four-manifold of a Heegaard triple

The four-manifold of a Heegaard triple is the union of the product of the triangle with the surface
and of the products of the sides with the handlebodies.  Maps of these pieces which agree where the
pieces are glued give a map of the manifold.

## Main definitions

* `FloerAnalysis.TripleManifold.base h`: the product of the triangle and the surface.
* `FloerAnalysis.TripleManifold.handle h i`: the product of the `i`-th side and its handlebody.
* `FloerAnalysis.TripleManifold.part h J`: the union of the first and of the others for `i ∈ J`.
* `FloerAnalysis.TripleManifold.level h t`: the surface over a point of the triangle.
* `FloerAnalysis.TripleManifold.slice h t`: the handlebody over a point of a side.
* `FloerAnalysis.TripleManifold.shadow h`: the projection of the manifold to the triangle.

## Main results

* `FloerAnalysis.TripleManifold.exists_continuousOn_lift`: maps on a part of the manifold.
* `FloerAnalysis.TripleManifold.exists_retraction`: a handlebody is a retract of its part.
-/

open Set Topology Function
open scoped unitInterval

noncomputable section

namespace FloerAnalysis.TripleManifold

variable {S : Type} [TopologicalSpace S] {d : ℕ} {ι : Fin 3 → S → Manifold3.handlebody d}
  {X : Type} [TopologicalSpace X] (h : Space ι ≃ₜ X)

/-- The product of the triangle and the surface in the manifold. -/
def base : C(triangle × S, X) where
  toFun q := h (Quot.mk _ (.inl q))
  continuous_toFun := h.continuous.comp (continuous_quot_mk.comp continuous_inl)

/-- The product of a side of the triangle and its handlebody in the manifold. -/
def handle (i : Fin 3) : C(side i × Manifold3.handlebody d, X) where
  toFun q := h (Quot.mk _ (.inr ⟨i, q⟩))
  continuous_toFun := h.continuous.comp
    (continuous_quot_mk.comp (continuous_inr.comp continuous_sigmaMk))

/-- The pieces are glued along the products of the sides and the surface. -/
theorem base_eq_handle (i : Fin 3) (t : side i) (p : S) :
    base h (⟨t, t.2.1⟩, p) = handle h i (t, ι i p) :=
  congrArg h (Quot.sound (.mk i t p))

/-- The surface over a point of the triangle. -/
def level (t : triangle) : C(S, X) :=
  (base h).comp ⟨fun p => (t, p), by fun_prop⟩

/-- The handlebody over a point of a side of the triangle. -/
def slice {i : Fin 3} (t : side i) : C(Manifold3.handlebody d, X) :=
  (handle h i).comp ⟨fun u => (t, u), by fun_prop⟩

/-- The surface over a point of a side is the boundary of the handlebody. -/
theorem slice_apply {i : Fin 3} (t : side i) (p : S) :
    slice h t (ι i p) = level h ⟨t, t.2.1⟩ p :=
  (base_eq_handle h i t p).symm

/-- The projection of the manifold to the triangle. -/
def shadow (x : X) : ℂ := proj ι (h.symm x)

/-- The projection of the product of the triangle and the surface. -/
@[simp]
theorem shadow_base (q : triangle × S) : shadow h (base h q) = q.1 :=
  congrArg (proj ι) (h.symm_apply_apply _)

/-- The projection of the product of a side and its handlebody. -/
@[simp]
theorem shadow_handle (i : Fin 3) (q : side i × Manifold3.handlebody d) :
    shadow h (handle h i q) = q.1 :=
  congrArg (proj ι) (h.symm_apply_apply _)

/-- The projection is continuous. -/
theorem continuous_shadow : Continuous (shadow h) :=
  (continuous_quot_lift _ ((continuous_subtype_val.comp continuous_fst).sumElim
    (continuous_sigma fun _ => continuous_subtype_val.comp continuous_fst))).comp h.symm.continuous

/-- The union of the product of the triangle and the surface and of the products of the sides with
the numbers in `J` and their handlebodies. -/
def part (J : Set (Fin 3)) : Set X :=
  range (base h) ∪ ⋃ i ∈ J, range (handle h i)

/-- The pieces cover the manifold. -/
theorem part_univ : part h univ = univ := by
  refine eq_univ_of_forall fun x => ?_
  obtain ⟨y, rfl⟩ := h.surjective x
  induction y using Quot.ind with
  | mk y =>
    rcases y with q | ⟨i, q⟩
    · exact Or.inl ⟨q, rfl⟩
    · exact Or.inr (mem_iUnion₂.2 ⟨i, mem_univ i, q, rfl⟩)

/-- Functions on the pieces which agree where they are glued give a function on the manifold. -/
theorem exists_lift {Y : Type*} (f₀ : triangle × S → Y)
    (f : ∀ i, side i × Manifold3.handlebody d → Y)
    (hf : ∀ i (t : side i) p, f₀ (⟨t, t.2.1⟩, p) = f i (t, ι i p)) :
    ∃ F : X → Y, (∀ q, F (base h q) = f₀ q) ∧ ∀ i q, F (handle h i q) = f i q := by
  let F : Space ι → Y := Quot.lift (Sum.elim f₀ fun q => f q.1 q.2) fun _ _ hq => by
    cases hq with
    | mk i t p => exact hf i t p
  exact ⟨F ∘ h.symm, fun q => congrArg F (h.symm_apply_apply _),
    fun i q => congrArg F (h.symm_apply_apply _)⟩

/-- **Maps on a part of the manifold.**  Families of maps of the pieces of a part which agree where
these are glued give a family of maps of the part. -/
theorem exists_continuousOn_lift [CompactSpace S] [T2Space X] (hι : ∀ i, Injective (ι i))
    (J : Set (Fin 3)) {Y : Type*} [TopologicalSpace Y] [Nonempty Y]
    {f₀ : I × (triangle × S) → Y} {f : ∀ i, I × (side i × Manifold3.handlebody d) → Y}
    (hf₀ : Continuous f₀) (hf : ∀ i ∈ J, Continuous (f i))
    (hff : ∀ i ∈ J, ∀ s (t : side i) p, f₀ (s, (⟨t, t.2.1⟩, p)) = f i (s, (t, ι i p))) :
    ∃ F : I × X → Y, ContinuousOn F (univ ×ˢ part h J) ∧
      (∀ s q, F (s, base h q) = f₀ (s, q)) ∧ ∀ i ∈ J, ∀ s q, F (s, handle h i q) = f i (s, q) := by
  classical
  obtain ⟨F, hF₀, hF⟩ := exists_lift h (Y := I → Y) (fun q s => f₀ (s, q))
    (fun i q s => if i ∈ J then f i (s, q) else extend (ι i)
      (fun p => f₀ (s, (⟨q.1, q.1.2.1⟩, p))) (fun _ => Classical.arbitrary Y) q.2)
    fun i t p => funext fun s => by
      by_cases hi : i ∈ J
      · rw [if_pos hi]
        exact hff i hi s t p
      · rw [if_neg hi, (hι i).extend_apply]
  have hF' : ∀ i ∈ J, ∀ s q, F (handle h i q) s = f i (s, q) := fun i hi s q =>
    (congrFun (hF i q) s).trans (if_pos hi)
  refine ⟨fun z => F z.2 z.1, ?_, fun s q => congrFun (hF₀ q) s, hF'⟩
  have key : ∀ {A : Type} [TopologicalSpace A] [CompactSpace A] (P : C(A, X)),
      Continuous (fun z : I × A => F (P z.2) z.1) →
        ContinuousOn (fun z : I × X => F z.2 z.1) (univ ×ˢ range P) := fun P hP => by
    have e : (univ : Set I) ×ˢ range P = Prod.map id P '' univ := by
      rw [image_univ, range_prodMap, range_id]
    rw [e]
    exact TopManifold.continuousOn_image_of_isCompact isCompact_univ
      (continuous_id.prodMap P.continuous).continuousOn hP.continuousOn
  have hcl : ∀ {A : Type} [TopologicalSpace A] [CompactSpace A] (P : C(A, X)),
      IsClosed ((univ : Set I) ×ˢ range P) := fun P =>
    isClosed_univ.prod (isCompact_range P.continuous).isClosed
  have : CompactSpace triangle := isCompact_iff_compactSpace.1 isCompact_triangle
  have : CompactSpace (Manifold3.handlebody d) :=
    isCompact_iff_compactSpace.1 (Manifold3.isCompact_handlebody d)
  have : ∀ i, CompactSpace (side i) := fun i => isCompact_iff_compactSpace.1
    (isCompact_triangle.inter_right (isClosed_eq (contDiff_coord i).continuous continuous_const))
  rw [part, prod_union, prod_iUnion₂]
  refine (key (base h) (hf₀.congr fun z => (congrFun (hF₀ z.2) z.1).symm)).union_of_isClosed
    (LocallyFinite.continuousOn_iUnion (locallyFinite_of_finite _)
      (fun i => isClosed_iUnion_of_finite fun _ => hcl _) fun i => ?_) (hcl _)
      (isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun _ => hcl _)
  by_cases hi : i ∈ J
  · simp only [hi, iUnion_true]
    exact key (handle h i) ((hf i hi).congr fun z => (hF' i hi z.1 z.2).symm)
  · simp only [hi, iUnion_false]
    exact continuousOn_empty _

/-- The handlebody at a side is a retract of the union of its piece and the product. -/
theorem exists_retraction [CompactSpace S] [T2Space X] [Nonempty S] (hι : ∀ i, IsEmbedding (ι i))
    (i : Fin 3) : ∃ F : X → Manifold3.handlebody d, ContinuousOn F (part h {i}) ∧
      (∀ q, F (base h q) = ι i q.2) ∧ ∀ q, F (handle h i q) = q.2 := by
  have : Nonempty (Manifold3.handlebody d) := ⟨ι i (Classical.arbitrary S)⟩
  obtain ⟨F, hF, hF₀, hFi⟩ := exists_continuousOn_lift h (fun i => (hι i).injective) {i}
    (f₀ := fun z => ι i z.2.2) (f := fun _ z => z.2.2)
    ((hι i).continuous.comp (by fun_prop)) (fun _ _ => by fun_prop)
    fun j hj s t p => by
      obtain rfl : j = i := hj
      rfl
  exact ⟨fun x => F (0, x), hF.comp (by fun_prop) fun x hx => ⟨mem_univ _, hx⟩, hF₀ 0, hFi i rfl 0⟩

/-- The product of the triangle and the surface projects to the surface. -/
theorem exists_fibreCoord [CompactSpace S] [T2Space X] [Nonempty S] (hι : ∀ i, Injective (ι i)) :
    ∃ R : X → S, ContinuousOn R (part h ∅) ∧ ∀ q, R (base h q) = q.2 := by
  obtain ⟨F, hF, hF₀, -⟩ := exists_continuousOn_lift h hι ∅ (f₀ := fun z => z.2.2)
    (f := fun _ _ => Classical.arbitrary S) (by fun_prop) (fun _ _ => by fun_prop)
    fun j hj => (notMem_empty j hj).elim
  exact ⟨fun x => F (0, x), hF.comp (by fun_prop) fun x hx => ⟨mem_univ _, hx⟩, hF₀ 0⟩

end FloerAnalysis.TripleManifold
