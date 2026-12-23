/-
A four-manifold glued from the products of the interval and three open handlebodies.
-/
import Canon.Lemmas.HeegaardFloer.TripleManifold.Model.Orientation
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.FamilyGluing
import Canon.Lemmas.Manifold.Orientation.ProdMap
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Manifold.Orientation.Interval

/-!
# Gluing open handlebodies to a four-manifold

The products of the interval and three open handlebodies with one boundary surface `S` are glued to
a four-manifold: their ends overlap in the product of the large triangle and `S`.

## Main definition and result

* `FloerAnalysis.TripleManifold.IsGluing k j f`: a space is glued in this way.
* `FloerAnalysis.TripleManifold.exists_isGluing`: the glued manifold exists.
-/

open Set Topology Function Filter
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.TripleManifold

variable {S : Type} {V : Fin 3 → Type} [∀ i, TopologicalSpace (V i)] {k : ∀ i, S × ℝ → V i}

/-- The space `X` is *glued* by the maps `j i` from the products of the interval and the spaces
`V i` with the ends `k i`.  The map `f` is the common form of the maps of the ends: it is defined on
the product of the plane and the surface, and used over the large triangle without its corners. -/
structure IsGluing {X : Type} [TopologicalSpace X] (k : ∀ i, S × ℝ → V i)
    (j : ∀ i, unitInterval × V i → X) (f : ℂ × S → X) : Prop where
  /-- The products are open in the space. -/
  isOpenEmbedding : ∀ i, IsOpenEmbedding (j i)
  /-- They cover it. -/
  exists_eq : ∀ x, ∃ i y, j i y = x
  /-- The ends are parts of the product of the triangle and the surface. -/
  apply_end : ∀ i q, j i (Prod.map id (k i) q) = f (toPlane i q)
  /-- Two products meet only in their ends, where these meet in the product of the triangle and the
  surface. -/
  exists_toPlane_eq : ∀ i l x y, j i x = j l y → i ≠ l →
    ∃ q q', Prod.map id (k i) q = x ∧ Prod.map id (k l) q' = y ∧ toPlane i q = toPlane l q'

variable [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S]
  [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin 3)) (V i)] [∀ i, IsManifold (𝓡 3) ∞ (V i)]

/-- **Open handlebodies are glued to a four-manifold.**  The products of the interval and three
oriented three-manifolds with the ends `S × ℝ` are open in an oriented four-manifold, in which they
are glued along the product of the plane and the surface. -/
theorem exists_isGluing (oS : Manifold.Orientation 𝓘(ℝ, ℂ) S)
    {oV : ∀ i, Manifold.Orientation (𝓡 3) (V i)}
    (hk : ∀ i, IsLocalDiffeomorph (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (k i))
    (hki : ∀ i, Injective (k i))
    (hko : ∀ i, (oS.prod Diag.lineOrientation).Preserves (oV i) (k i)) :
    ∃ (X : Type) (_ : TopologicalSpace X)
      (_ : ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanSpace ℝ (Fin 3))) X)
      (_ : IsManifold ((𝓡∂ 1).prod (𝓡 3)) ∞ X)
      (o : Manifold.Orientation ((𝓡∂ 1).prod (𝓡 3)) X) (j : ∀ i, unitInterval × V i → X)
      (f : ℂ × S → X), IsGluing k j f ∧
        (∀ i, IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 3)) ((𝓡∂ 1).prod (𝓡 3)) ∞ (j i)) ∧
        (∀ i, ((Manifold.Orientation.icc 0 1).prod (oV i)).Preserves o (j i)) ∧
        ∀ q, q.1 ∈ openTriangle →
          MDifferentiableAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ((𝓡∂ 1).prod (𝓡 3)) f q ∧
            (PlanarDomain.planeOrientation.prod oS).PreservesAt o f q := by
  let c (i : Fin 3) : unitInterval × S × ℝ → unitInterval × V i := Prod.map id (k i)
  let oP (i : Fin 3) : Manifold.Orientation ((𝓡∂ 1).prod (𝓡 3)) (unitInterval × V i) :=
    (Manifold.Orientation.icc 0 1).prod (oV i)
  have hN (i : Fin 3) := preserves_toPlane oS i
  have hP (i : Fin 3) : ((Manifold.Orientation.icc 0 1).prod
      (oS.prod Diag.lineOrientation)).Preserves (oP i) (c i) := fun q =>
    (Manifold.Orientation.preservesAt_id _ _).prodMap (hko i _) mdifferentiableAt_id
      ((hk i).contMDiff.mdifferentiable (by simp) _)
  have hc (i : Fin 3) : Injective (c i) := injective_id.prodMap (hki i)
  have hcd (i : Fin 3) : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)))
      ((𝓡∂ 1).prod (𝓡 3)) ∞ (c i) :=
    (Diffeomorph.refl (𝓡∂ 1) unitInterval ∞).isLocalDiffeomorph.prodMap (hk i)
  have hcm (i : Fin 3) := (hcd i).contMDiff.mdifferentiable (by simp)
  have htm (i : Fin 3) := (contMDiff_toPlane (S := S) i).mdifferentiable (by simp)
  -- the points of the glued space are those of the plane times the surface and those of the cores
  let part (i : Fin 3) : unitInterval × V i → (ℂ × S) ⊕ Σ i, unitInterval × V i :=
    extend (c i) (Sum.inl ∘ toPlane i) fun x => Sum.inr ⟨i, x⟩
  have hp (i : Fin 3) (q) : part i (c i q) = .inl (toPlane i q) := (hc i).extend_apply ..
  have hp' (i : Fin 3) (x) (hx : x ∉ range (c i)) : part i x = .inr ⟨i, x⟩ :=
    extend_apply' _ _ _ hx
  let Z := {z // ∃ i x, part i x = z}
  let j (i : Fin 3) (x : unitInterval × V i) : Z := ⟨part i x, i, x, rfl⟩
  have hj (i : Fin 3) : Injective (j i) := fun x y h => by
    have h1 : part i x = part i y := congrArg Subtype.val h
    by_cases hx : x ∈ range (c i) <;> by_cases hy : y ∈ range (c i)
    · obtain ⟨q, rfl⟩ := hx
      obtain ⟨q', rfl⟩ := hy
      rw [hp, hp] at h1
      rw [injective_toPlane i (Sum.inl_injective h1)]
    · obtain ⟨q, rfl⟩ := hx
      simp [hp, hp' i y hy] at h1
    · obtain ⟨q, rfl⟩ := hy
      simp [hp, hp' i x hx] at h1
    · simpa [hp' i y hy, hp' i x hx] using h1
  have heq (i l : Fin 3) (x y) (h : j i x = j l y) (hil : i ≠ l) :
      ∃ q q', c i q = x ∧ c l q' = y ∧ toPlane i q = toPlane l q' := by
    have h1 : part i x = part l y := congrArg Subtype.val h
    by_cases hx : x ∈ range (c i) <;> by_cases hy : y ∈ range (c l)
    · obtain ⟨q, rfl⟩ := hx
      obtain ⟨q', rfl⟩ := hy
      rw [hp, hp] at h1
      exact ⟨q, q', rfl, rfl, Sum.inl_injective h1⟩
    · obtain ⟨q, rfl⟩ := hx
      simp [hp, hp' l y hy] at h1
    · obtain ⟨q, rfl⟩ := hy
      simp [hp, hp' i x hx] at h1
    · simp [hp' l y hy, hp' i x hx, hil] at h1
  -- the changes from one product to another are smooth and preserve the orientations
  obtain ⟨_, _, _, o, h⟩ := Manifold.exists_familyGluing oP hj
    (fun ⟨_, i, x, h⟩ => ⟨i, x, Subtype.ext h⟩) fun i l x y h hil => by
      obtain ⟨q, q', rfl, rfl, hq⟩ := heq i l x y h hil
      have h1 : coord l (toPlane i q).1 ∈ Ioo (-1) 1 := hq ▸ coord_toPlane_mem_Ioo l q'
      have h2 : ∀ᶠ p in 𝓝 q, toPlane l (ofPlane l (toPlane i p)) = toPlane i p := by
        have h3 : Continuous fun p => coord l (toPlane (S := S) i p).1 :=
          (contDiff_coord l).continuous.comp (continuous_fst.comp (contMDiff_toPlane i).continuous)
        filter_upwards [h3.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds h1)] with p hp
        exact toPlane_ofPlane (toPlane_mem_largeTriangle i p) hp
      let φ := extend (c i) (c l ∘ ofPlane l ∘ toPlane i) fun _ => c l q'
      have hφ : φ ∘ c i = c l ∘ ofPlane l ∘ toPlane i := extend_comp (hc i) _ _
      have h3 := contMDiffAt_ofPlane_toPlane h1
      have h4 : ContMDiffAt ((𝓡∂ 1).prod (𝓡 3)) ((𝓡∂ 1).prod (𝓡 3)) ∞ φ (c i q) := by
        rw [← (hcd i q).contMDiffAt_comp_iff, hφ]
        exact (hcd l).contMDiff.contMDiffAt.comp q h3
      have h5 := h3.mdifferentiableAt (by simp)
      refine ⟨φ, ?_, h4, (hP i q).of_comp_right ?_ (h4.mdifferentiableAt (by simp)) (hcm i q), ?_⟩
      · refine (congrFun hφ q).trans ?_
        rw [comp_apply, comp_apply, hq, ofPlane_toPlane]
      · rw [hφ]
        refine (hP l _).comp ((hN l _).of_comp_left ?_ (htm l _) h5) (hcm l _) h5
        exact (hN i q).congr_of_eventuallyEq (h2.mono fun p hp => hp.symm)
      · rw [← (hcd i).isLocalHomeomorph.map_nhds_eq, eventually_map]
        filter_upwards [h2] with p hp'
        refine Subtype.ext ?_
        show part l ((φ ∘ c i) p) = part i (c i p)
        rw [hφ, comp_apply, comp_apply, hp, hp, hp']
  -- the common form of the maps of the ends
  let F (s : Fin 3 × unitInterval × S × ℝ) : ℂ × S := toPlane s.1 s.2
  let f : ℂ × S → Z := extend F (fun s => j s.1 (c s.1 s.2)) fun p => j 0 (c 0 (0, p.2, 0))
  have hf (i : Fin 3) (q) : f (toPlane i q) = j i (c i q) :=
    FactorsThrough.extend_apply (f := F) (fun s s' hs => Subtype.ext <| by
      show part s.1 (c s.1 s.2) = part s'.1 (c s'.1 s'.2)
      rw [hp, hp]
      exact congrArg Sum.inl hs) _ (i, q)
  refine ⟨Z, _, _, ‹_›, o, j, f, ⟨fun i => (h i).1, ?_, fun i q => (hf i q).symm, heq⟩,
    fun i => (h i).2.1, fun i => (h i).2.2, fun q hq => ?_⟩
  · rintro ⟨_, i, x, rfl⟩
    exact ⟨i, x, rfl⟩
  obtain ⟨i, hi⟩ := exists_coord_mem_Ioo (interior_subset hq)
  have ht : ∀ᶠ p : ℂ × S in 𝓝 q, p.1 ∈ largeTriangle :=
    continuous_fst.continuousAt.preimage_mem_nhds <| mem_of_superset
      (isOpen_interior.mem_nhds hq) (interior_subset.trans triangle_subset_largeTriangle)
  have h1 : ∀ᶠ p : ℂ × S in 𝓝 q, toPlane i (ofPlane i p) = p := by
    filter_upwards [ht, ((contDiff_coord i).continuous.comp continuous_fst).continuousAt
      |>.preimage_mem_nhds (isOpen_Ioo.mem_nhds hi)] with p hp hp'
    exact toPlane_ofPlane hp hp'
  have h2 : j i ∘ c i ∘ ofPlane i =ᶠ[𝓝 q] f := by
    filter_upwards [h1] with p hp
    rw [comp_apply, comp_apply, ← hf, hp]
  have h3 := ((contMDiffWithinAt_ofPlane ht.self_of_nhds hi).contMDiffAt (by
    filter_upwards [ht] with p hp using ⟨hp, trivial⟩)).mdifferentiableAt (by simp)
  have h4 := (hcm i _).comp q h3
  have h5 := (h i).2.1.contMDiff.mdifferentiable (by simp)
  refine ⟨((h5 _).comp q h4).congr_of_eventuallyEq h2.symm,
    Manifold.Orientation.PreservesAt.congr_of_eventuallyEq (((h i).2.2 _).comp ((hP i _).comp
      ((hN i _).of_comp_left ?_ (htm i _) h3) (hcm i _) h3) (h5 _) h4) h2⟩
  exact (Manifold.Orientation.preservesAt_id _ _).congr_of_eventuallyEq
    (h1.mono fun p hp => hp.symm)

end FloerAnalysis.TripleManifold
