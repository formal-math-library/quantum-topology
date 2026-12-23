/-
The prism over a triangulated surface as a triangulated cylinder with full ends.
-/
import Canon.DefectTQFT.Orbifold.Proofs.Family.States
import Canon.DefectTQFT.Orbifold.Proofs.Family.Transport
import Canon.Lemmas.DefectTQFT.Orbifold.CylinderTriangulation
import Canon.Lemmas.DefectTQFT.RTDefect.TwoLayerPrism
import Canon.Lemmas.HQFT.StateSum.Renumber

/-!
# The prism over a triangulated surface

The cylinder over a triangulated surface has a triangulation with three copies of every vertex, at
the in-end, in the middle and at the out-end.  In the numbers of the vertices these come one after
the other, and over a triangle with the vertices `a < b < c` every four consecutive ones of the nine
copies span a tetrahedron.  So the tetrahedra stand in columns over the triangles.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.IsColumnar K π`: the tetrahedra of `K` stand in columns.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_twoLayers`: two layers of prisms have full ends.
* `FurtherTheorems.GeneralisedOrbifolds.exists_prismTriangulation`: the triangulation.
* `FurtherTheorems.GeneralisedOrbifolds.exists_isColumnar`: its columns.
-/

open Set Function AbstractSimplicialComplex TriangulationB DefectTQFT DefectTQFT.RTDefect
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

/-- A simplex of a prism is made of a lower and an upper part, in this order. -/
theorem exists_of_mem_prismFaces {X : Type*} [TopologicalSpace X] {S : TriangulationB X}
    {t : Finset (Fin (S.numVertices + S.numVertices))} (ht : t ∈ S.prismFaces) :
    ∃ a b : Finset (Fin S.numVertices), a ∪ b ∈ S.faces ∧ (∀ i ∈ a, ∀ j ∈ b, i ≤ j) ∧
      t = a.image (Fin.castAdd S.numVertices) ∪ b.image (Fin.natAdd S.numVertices) := by
  classical
  have h : t = ({i | Fin.castAdd S.numVertices i ∈ t} : Finset _).image
      (Fin.castAdd S.numVertices) ∪ ({i | Fin.natAdd S.numVertices i ∈ t} : Finset _).image
        (Fin.natAdd S.numVertices) := by
    refine Finset.Subset.antisymm (fun k hk => ?_) (Finset.union_subset
      (Finset.image_subset_iff.2 fun i hi => (Finset.mem_filter.1 hi).2)
      (Finset.image_subset_iff.2 fun i hi => (Finset.mem_filter.1 hi).2))
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    induction k using Fin.addCases with
    | left i => exact Or.inl ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩, rfl⟩
    | right i => exact Or.inr ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩, rfl⟩
  refine ⟨_, _, ?_, fun i hi j hj => ht.2 j i (Finset.mem_filter.1 hj).2 (Finset.mem_filter.1 hi).2,
    h⟩
  have e := ht.1
  rw [h, Finset.image_union, Finset.image_image, Finset.image_image,
    show prismProj _ ∘ Fin.castAdd S.numVertices = id from funext (prismProj_castAdd _),
    show prismProj _ ∘ Fin.natAdd S.numVertices = id from funext (prismProj_natAdd _),
    Finset.image_id, Finset.image_id] at e
  exact e

variable {M : BordismB.ClosedOrientedManifold 2}

/-- The lower half of the cylinder has its in-end. -/
theorem halfMap_inEnd (x : M.carrier) :
    halfMap (m := 2) 0 ((BordismB.cylinder M).inEnd x) = (BordismB.cylinder M).inEnd x := by
  have e : (BordismB.cylinder M).inEnd x = toPrismSpace 2 M.carrier (0, x) :=
    congrArg (fun z => toPrismSpace 2 M.carrier (z, x)) ((congrArg (projIcc (0 : ℝ) 1 zero_le_one)
      (IntervalModel.collar_eq ((BordismB.halfLine_coord_eq_zero_iff _).2 rfl))).trans
        (projIcc_left _))
  rw [e, halfMap_apply]
  exact congrArg (fun z => toPrismSpace 2 M.carrier (z, x)) (Subtype.ext (by simp [coe_halfParam]))

/-- The upper half of the cylinder has its out-end. -/
theorem halfMap_outEnd (x : M.carrier) :
    halfMap (m := 2) 1 ((BordismB.cylinder M).outEnd x) = (BordismB.cylinder M).outEnd x := by
  have e : (BordismB.cylinder M).outEnd x = toPrismSpace 2 M.carrier (1, x) :=
    congrArg (fun z => toPrismSpace 2 M.carrier (z, x)) ((congrArg (fun r => projIcc (0 : ℝ) 1
      zero_le_one (1 - r)) (IntervalModel.collar_eq
        ((BordismB.halfLine_coord_eq_zero_iff _).2 rfl))).trans
          ((congrArg _ (sub_zero _)).trans (projIcc_right _)))
  rw [e, halfMap_apply]
  exact congrArg (fun z => toPrismSpace 2 M.carrier (z, x)) (Subtype.ext (by
    rw [coe_halfParam]
    norm_num))

/-- **Two layers of prisms** triangulate the cylinder with full ends. -/
theorem exists_twoLayers (τ : OrderedTriangulation M) :
    ∃ (A : FullEndsTriangulation (BordismB.cylinder M) τ.toTriangulation τ.toTriangulation)
      (c : Fin 3 → Fin τ.toTriangulation.numVertices → Fin A.T.numVertices),
      A.ι₀ = c 0 ∧ A.ι₁ = c 2 ∧ Bijective (uncurry c) ∧
      ∀ s ∈ A.T.faces, ∃ (l : Fin 2) (a b : Finset (Fin τ.toTriangulation.numVertices)),
        a ∪ b ∈ τ.toTriangulation.faces ∧ (∀ i ∈ a, ∀ j ∈ b, i ≤ j) ∧
          s = a.image (c l.castSucc) ∪ b.image (c l.succ) := by
  classical
  obtain ⟨T, g₀, g₁, hA, hT⟩ := exists_twoLayerPrism (m := 2) τ.isOfClass
  let c : Fin 3 → Fin τ.toTriangulation.numVertices → Fin T.numVertices :=
    ![g₀ ∘ Fin.castAdd _, g₀ ∘ Fin.natAdd _, g₁ ∘ Fin.natAdd _]
  have h₀ : ∀ a b, g₀ (Fin.castAdd _ a) ≠ g₁ b := fun a b h => by
    obtain ⟨u, hu, -⟩ := hA.inter _ _ h
    exact castAdd_ne_natAdd _ _ hu.symm
  have h₁ : ∀ a b, g₀ a ≠ g₁ (Fin.natAdd _ b) := fun a b h => by
    obtain ⟨u, -, hu⟩ := hA.inter _ _ h
    exact castAdd_ne_natAdd _ _ hu
  have hc : Bijective (uncurry c) := by
    refine ⟨?_, fun v => ?_⟩
    · rintro ⟨i, a⟩ ⟨j, b⟩ h
      fin_cases i <;> fin_cases j
      · exact congrArg (Prod.mk _) (Fin.castAdd_injective _ _ (hA.strictMono₀.injective h))
      · exact absurd (hA.strictMono₀.injective h) (castAdd_ne_natAdd _ _)
      · exact absurd h (h₀ _ _)
      · exact absurd (hA.strictMono₀.injective h).symm (castAdd_ne_natAdd _ _)
      · exact congrArg (Prod.mk _) (Fin.natAdd_injective _ _ (hA.strictMono₀.injective h))
      · exact absurd h (h₁ _ _)
      · exact absurd h.symm (h₀ _ _)
      · exact absurd h.symm (h₁ _ _)
      · exact congrArg (Prod.mk _) (Fin.natAdd_injective _ _ (hA.strictMono₁.injective h))
    · rcases hA.cover v with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;> induction x using Fin.addCases with
      | left i => first | exact ⟨(0, i), rfl⟩ | exact ⟨(1, i), hA.comm i⟩
      | right i => first | exact ⟨(1, i), rfl⟩ | exact ⟨(2, i), rfl⟩
  have hfaces : ∀ s ∈ T.faces, ∃ (l : Fin 2) (a b : Finset (Fin τ.toTriangulation.numVertices)),
      a ∪ b ∈ τ.toTriangulation.faces ∧ (∀ i ∈ a, ∀ j ∈ b, i ≤ j) ∧
        s = a.image (c l.castSucc) ∪ b.image (c l.succ) := fun s hs => by
    rcases hA.exists_mem s hs with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩ <;>
      obtain ⟨a, b, hab, hle, rfl⟩ := exists_of_mem_prismFaces ht
    · refine ⟨0, a, b, hab, hle, ?_⟩
      rw [Finset.image_union, Finset.image_image, Finset.image_image]
      rfl
    · refine ⟨1, a, b, hab, hle, ?_⟩
      rw [Finset.image_union, Finset.image_image, Finset.image_image,
        show g₁ ∘ Fin.castAdd _ = g₀ ∘ Fin.natAdd _ from (funext hA.comm).symm]
      rfl
  -- the level of a vertex of a simplex
  have hlevel : ∀ (m : Fin 3) (i : Fin τ.toTriangulation.numVertices) (l : Fin 2)
      (a b : Finset (Fin τ.toTriangulation.numVertices)),
      c m i ∈ a.image (c l.castSucc) ∪ b.image (c l.succ) →
        m = l.castSucc ∧ i ∈ a ∨ m = l.succ ∧ i ∈ b := fun m i l a b h => by
    rcases Finset.mem_union.1 h with h | h <;> obtain ⟨j, hj, e⟩ := Finset.mem_image.1 h <;>
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 (hc.1 (a₁ := (_, j)) (a₂ := (m, i)) e)
    exacts [Or.inl ⟨rfl, hj⟩, Or.inr ⟨rfl, hj⟩]
  have hmem : ∀ m s, s.image (c m) ∈ T.faces → s ∈ τ.toTriangulation.faces := fun m s hs => by
    obtain ⟨l, a, b, hab, -, e⟩ := hfaces _ hs
    refine τ.toTriangulation.down_closed _ hab _ (fun i hi => ?_)
      (Finset.image_nonempty.1 (T.nonempty_of_mem _ hs))
    exact Finset.mem_union.2 ((hlevel m i l a b (e ▸ Finset.mem_image_of_mem _ hi)).imp And.right
      And.right)
  refine ⟨{ T := T
            isOfClass := hT
            ι₀ := c 0
            ι₁ := c 2
            strictMono₀ := hA.strictMono₀.comp (Fin.strictMono_castAdd _)
            strictMono₁ := hA.strictMono₁.comp (Fin.strictMono_natAdd _)
            mem_iff₀ := fun s => ⟨hmem 0 s, fun hs => ?_⟩
            mem_iff₁ := fun s => ⟨hmem 2 s, fun hs => ?_⟩
            ne := fun a b h => ?_
            notMem := fun a b h => ?_
            apply₀ := fun y y' h => ?_
            apply₁ := fun y y' h => ?_ }, c, rfl, rfl, hc, hfaces⟩
  · have h := hA.mem₀ _ (τ.toTriangulation.map_castAdd_mem_prismFaces hs)
    rw [Finset.map_eq_image, Finset.image_image] at h
    exact h
  · have h := hA.mem₁ _ (τ.toTriangulation.map_natAdd_mem_prismFaces hs)
    rw [Finset.map_eq_image, Finset.image_image] at h
    exact h
  · exact absurd (congrArg Prod.fst (hc.1 (a₁ := (0, a)) (a₂ := (2, b)) h))
      (show (0 : Fin 3) ≠ 2 by decide)
  · obtain ⟨l, a', b', -, -, e⟩ := hfaces _ h
    have ha := hlevel 0 a l a' b' (e ▸ Finset.mem_insert_self _ _)
    have hb := hlevel 2 b l a' b' (e ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    fin_cases l <;> simp [Fin.ext_iff] at ha hb
  · obtain ⟨z, hz⟩ := HQFT.StateSum.exists_extend_mem_stdRealization
      (T' := prismCylinder (m := 2) τ.toTriangulation)
      (Fin.castAdd_injective _ τ.toTriangulation.numVertices)
      (fun s hs => ((cylinderTriangulation τ).inVertex_mem s hs)) y
    have hzv : ∀ v, z.1 (Fin.castAdd τ.toTriangulation.numVertices v) = y.1 v := fun v =>
      (congrFun hz _).trans ((Fin.castAdd_injective _ _).extend_apply _ _ v)
    exact (hA.apply₀ z y' (apply_eq_of_comp_eq hA.strictMono₀.injective
      (Fin.castAdd_injective _ _) y z y' hzv h)).trans ((congrArg (halfMap 0)
        ((cylinderTriangulation τ).inVertex_apply y z _
          ((BordismB.halfLine_coord_eq_zero_iff _).2 rfl) hzv)).trans (halfMap_inEnd _))
  · obtain ⟨z, hz⟩ := HQFT.StateSum.exists_extend_mem_stdRealization
      (T' := prismCylinder (m := 2) τ.toTriangulation)
      (Fin.natAdd_injective _ τ.toTriangulation.numVertices)
      (fun s hs => ((cylinderTriangulation τ).outVertex_mem s hs)) y
    have hzv : ∀ v, z.1 (Fin.natAdd τ.toTriangulation.numVertices v) = y.1 v := fun v =>
      (congrFun hz _).trans ((Fin.natAdd_injective _ _).extend_apply _ _ v)
    exact (hA.apply₁ z y' (apply_eq_of_comp_eq hA.strictMono₁.injective
      (Fin.natAdd_injective _ _) y z y' hzv h)).trans ((congrArg (halfMap 1)
        ((cylinderTriangulation τ).outVertex_apply y z _
          ((BordismB.halfLine_coord_eq_zero_iff _).2 rfl) hzv)).trans (halfMap_outEnd _))

/-- **The prism over a triangulated surface.**  The vertices of the cylinder are three copies of
those of the surface, one after the other, and a tetrahedron over a triangle `s` doubles one of its
vertices `i`: it has the copies of `i` and of the later vertices at one level and those of `i` and
of the earlier ones at the next. -/
theorem exists_prismTriangulation (τ : OrderedTriangulation M) :
    ∃ (K : BordismTriangulation (BordismB.cylinder M) τ τ)
      (c : Fin 3 → Fin τ.toTriangulation.numVertices → Fin K.toTriangulation.numVertices),
      K.IsFull ∧ c 0 = K.inVertex ∧ c 2 = K.outVertex ∧ Bijective (uncurry c) ∧
      (∀ l, StrictMono (c l)) ∧ (∀ l l', l < l' → ∀ v w, c l v < c l' w) ∧
      ∀ σ : K.toTriangulation.Simplex 3, ∃ s ∈ τ.toTriangulation.faces, ∃ i ∈ s, ∃ l : Fin 2,
        σ.1 = ({v ∈ s | i ≤ v} : Finset _).image (c l.castSucc) ∪
          ({v ∈ s | v ≤ i} : Finset _).image (c l.succ) := by
  classical
  -- the surface with the reversed order
  obtain ⟨ε, hε⟩ := exists_sign _ (τ.isOfClass.reindex Fin.revPerm)
  obtain ⟨A, c, h₀, h₂, hc, hfaces⟩ := exists_twoLayers
    ⟨τ.toTriangulation.reindex Fin.revPerm, τ.isOfClass.reindex Fin.revPerm, ε, hε⟩
  let e := τ.toTriangulation.reindexVertex Fin.revPerm
  have he : ∀ i j, e i ≤ e j ↔ j ≤ i := fun i j => Fin.rev_le_rev
  let E : EndIso τ.toTriangulation (τ.toTriangulation.reindex Fin.revPerm) id :=
    ⟨e, image_mem_reindex_faces_iff, TriangulationB.reindex_apply⟩
  let φ : Fin 3 × Fin τ.toTriangulation.numVertices ≃ Fin A.T.numVertices :=
    ((Equiv.refl _).prodCongr e).trans (Equiv.ofBijective _ hc)
  let σ := φ.symm.trans finProdFinEquiv
  have hσ : ∀ l v, σ (c l (e v)) = finProdFinEquiv (l, v) := fun l v =>
    congrArg finProdFinEquiv (φ.symm_apply_apply (l, v))
  have hlt : ∀ l l' (v w : Fin τ.toTriangulation.numVertices), l < l' ∨ l = l' ∧ v < w →
      (finProdFinEquiv (l, v) : Fin (3 * _)) < finProdFinEquiv (l', w) := fun l l' v w h => by
    rw [Fin.lt_def, finProdFinEquiv_apply_val, finProdFinEquiv_apply_val]
    rcases h with h | ⟨rfl, h⟩
    · have := Nat.mul_le_mul_left τ.toTriangulation.numVertices (Nat.succ_le_of_lt h)
      rw [Nat.mul_succ] at this
      have hv := v.2
      show (v : ℕ) + _ * (l : ℕ) < (w : ℕ) + _ * (l' : ℕ)
      omega
    · exact Nat.add_lt_add_right h _
  let K := (A.transport (Diffeomorph.refl _ _ _) E E (fun _ => rfl) (fun _ => rfl) σ
    (fun v w h => by
      rw [h₀]
      exact ((hσ 0 v).trans_lt (hlt _ _ _ _ (Or.inr ⟨rfl, h⟩))).trans_eq (hσ 0 w).symm)
    fun v w h => by
      rw [h₂]
      exact ((hσ 2 v).trans_lt (hlt _ _ _ _ (Or.inr ⟨rfl, h⟩))).trans_eq
        (hσ 2 w).symm).toBordismTriangulation
  refine ⟨K, fun l v => finProdFinEquiv (l, v),
    FullEndsTriangulation.isFull_toBordismTriangulation _, funext fun v => ?_, funext fun v => ?_,
    finProdFinEquiv.bijective, fun l v w h => hlt _ _ _ _ (Or.inr ⟨rfl, h⟩),
    fun l l' h v w => hlt _ _ _ _ (Or.inl h), fun x => ?_⟩
  · exact (hσ 0 v).symm.trans (congrArg (fun f => σ (f (e v))) h₀.symm)
  · exact (hσ 2 v).symm.trans (congrArg (fun f => σ (f (e v))) h₂.symm)
  · obtain ⟨t, ht, hx⟩ := exists_of_mem_reindex_faces A.T σ x.2.1
    obtain ⟨l, a, b, hab, hle, rfl⟩ := hfaces t ht
    obtain ⟨a, rfl⟩ : ∃ a', a'.image e = a := ⟨a.image e.symm, by simp [Finset.image_image]⟩
    obtain ⟨b, rfl⟩ : ∃ b', b'.image e = b := ⟨b.image e.symm, by simp [Finset.image_image]⟩
    rw [← Finset.image_union] at hab
    replace hab := (E.mem_iff _).1 hab
    replace hle : ∀ i ∈ a, ∀ j ∈ b, j ≤ i := fun i hi j hj =>
      (he i j).1 (hle _ (Finset.mem_image_of_mem _ hi) _ (Finset.mem_image_of_mem _ hj))
    replace hx : a.image (fun v => finProdFinEquiv (l.castSucc, v)) ∪
        b.image (fun v => finProdFinEquiv (l.succ, v)) = x.1 := by
      rw [← hx, Finset.image_union, Finset.image_image, Finset.image_image, Finset.image_image,
        Finset.image_image]
      exact congrArg₂ _ (Finset.image_congr fun v _ => (hσ _ v).symm)
        (Finset.image_congr fun v _ => (hσ _ v).symm)
    -- one vertex is doubled
    obtain ⟨i, hi⟩ : (a ∩ b).Nonempty := by
      have h₃ : (a ∪ b).card ≤ 3 := by
        simpa using IsOfClass.card_le τ.isOfClass
          (fun y => BoundarylessManifold.isInteriorPoint) hab
      have h₄ := x.2.2
      rw [← hx] at h₄
      have h₅ := h₄.symm.trans_le ((Finset.card_union_le _ _).trans
        (add_le_add Finset.card_image_le Finset.card_image_le))
      have h₆ := Finset.card_union_add_card_inter a b
      exact Finset.card_pos.1 (by omega)
    obtain ⟨hia, hib⟩ := Finset.mem_inter.1 hi
    refine ⟨a ∪ b, hab, i, Finset.mem_union_left _ hia, l, hx.symm.trans ?_⟩
    congr 2 <;> ext v <;> rw [Finset.mem_filter, Finset.mem_union]
    · exact ⟨fun hv => ⟨Or.inl hv, hle v hv i hib⟩,
        fun hv => hv.1.elim id fun h => hv.2.antisymm (hle i hia v h) ▸ hia⟩
    · exact ⟨fun hv => ⟨Or.inr hv, hle i hia v hv⟩,
        fun hv => hv.1.elim (fun h => hv.2.antisymm (hle v h i hib) ▸ hib) id⟩

/-- **The tetrahedra of a triangulated cylinder stand in columns** over the triangles of its ends:
the projection `π` of the vertices maps every tetrahedron onto a triangle, with one value at its
first and its last vertex, and these two determine each other. -/
structure IsColumnar {τ : OrderedTriangulation M}
    (K : BordismTriangulation (BordismB.cylinder M) τ τ)
    (π : Fin K.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices) : Prop where
  isFull : K.IsFull
  map_inVertex : ∀ v, π (K.inVertex v) = v
  map_outVertex : ∀ v, π (K.outVertex v) = v
  /-- The vertices of the in-end come first. -/
  inVertex_lt : ∀ v w, v ∉ Set.range K.inVertex → K.inVertex w < v
  /-- The vertices of the out-end come last. -/
  lt_outVertex : ∀ v w, v ∉ Set.range K.outVertex → v < K.outVertex w
  image_mem : ∀ σ : K.toTriangulation.Simplex 3, σ.1.image π ∈ τ.toTriangulation.faces
  card_image : ∀ σ : K.toTriangulation.Simplex 3, (σ.1.image π).card = 3
  map_eq : ∀ σ : K.toTriangulation.Simplex 3, π (σ.vertex 0) = π (σ.vertex 3)
  vertex_eq_iff : ∀ σ σ' : K.toTriangulation.Simplex 3, σ.vertex 3 = σ'.vertex 3 ↔
    σ.vertex 0 = σ'.vertex 0

/-- **The prism stands in columns.** -/
theorem exists_isColumnar (τ : OrderedTriangulation M) :
    ∃ (K : BordismTriangulation (BordismB.cylinder M) τ τ) (π : _), IsColumnar K π := by
  classical
  obtain ⟨K, c, hK, h₀, h₂, hc, hmono, hlt, hcell⟩ := exists_prismTriangulation τ
  let π : Fin K.toTriangulation.numVertices → Fin τ.toTriangulation.numVertices := fun v =>
    ((Equiv.ofBijective _ hc).symm v).2
  have hπ : ∀ l v, π (c l v) = v := fun l v =>
    congrArg Prod.snd ((Equiv.ofBijective _ hc).symm_apply_apply (l, v))
  have key : ∀ σ : K.toTriangulation.Simplex 3, ∃ (s : Finset (Fin τ.toTriangulation.numVertices))
      (i : Fin τ.toTriangulation.numVertices) (l : Fin 2), s ∈ τ.toTriangulation.faces ∧
        σ.1.image π = s ∧ s.card = 3 ∧ σ.vertex 0 = c l.castSucc i ∧ σ.vertex 3 = c l.succ i := by
    intro σ
    obtain ⟨s, hs, i, hi, l, hσ⟩ := hcell σ
    have hil : c l.castSucc i ∈ σ.1 := hσ ▸ Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hi, le_rfl⟩))
    have hiu : c l.succ i ∈ σ.1 := hσ ▸ Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hi, le_rfl⟩))
    have hll := Fin.castSucc_lt_succ (i := l)
    have hle : ∀ x ∈ σ.1, c l.castSucc i ≤ x ∧ x ≤ c l.succ i := fun x hx => by
      rcases Finset.mem_union.1 (hσ ▸ hx) with h | h <;> obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 h
      · exact ⟨(hmono _).monotone (Finset.mem_filter.1 hv).2, (hlt _ _ hll _ _).le⟩
      · exact ⟨(hlt _ _ hll _ _).le, (hmono _).monotone (Finset.mem_filter.1 hv).2⟩
    have hex : ∀ x ∈ σ.1, ∃ j, σ.vertex j = x := fun x hx => by
      have := Finset.range_orderEmbOfFin σ.1 σ.2.2
      exact (Set.ext_iff.1 this x).2 hx
    have hs' : ({v ∈ s | i ≤ v} : Finset _) ∪ ({v ∈ s | v ≤ i} : Finset _) = s := by
      rw [← Finset.filter_or]
      exact Finset.filter_true_of_mem fun v _ => le_total _ _
    refine ⟨s, i, l, hs, ?_, ?_, ?_, ?_⟩
    · rw [hσ, Finset.image_union, Finset.image_image, Finset.image_image,
        show π ∘ c l.castSucc = id from funext (hπ _), show π ∘ c l.succ = id from funext (hπ _),
        Finset.image_id, Finset.image_id, hs']
    · have hint : ({v ∈ s | i ≤ v} : Finset _) ∩ ({v ∈ s | v ≤ i} : Finset _) = {i} := by
        ext v
        rw [Finset.mem_inter, Finset.mem_filter, Finset.mem_filter, Finset.mem_singleton]
        refine ⟨fun h => le_antisymm h.2.2 h.1.2, ?_⟩
        rintro rfl
        exact ⟨⟨hi, le_rfl⟩, hi, le_rfl⟩
      have hdisj : Disjoint (({v ∈ s | i ≤ v} : Finset _).image (c l.castSucc))
          (({v ∈ s | v ≤ i} : Finset _).image (c l.succ)) := by
        refine Finset.disjoint_left.2 fun x hx hx' => ?_
        obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨w, -, h⟩ := Finset.mem_image.1 hx'
        exact (hlt _ _ hll v w).ne' h
      have hcard := Finset.card_union_add_card_inter ({v ∈ s | i ≤ v} : Finset _)
        ({v ∈ s | v ≤ i} : Finset _)
      rw [hs', hint, Finset.card_singleton] at hcard
      have h₁ := σ.2.2
      rw [hσ, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _
        (hmono _).injective, Finset.card_image_of_injective _ (hmono _).injective, ← hcard] at h₁
      exact Nat.succ_injective h₁
    · obtain ⟨j, hj⟩ := hex _ hil
      exact le_antisymm ((σ.vertex.monotone (Fin.zero_le j)).trans_eq hj)
        (hle _ (Finset.orderEmbOfFin_mem _ _ _)).1
    · obtain ⟨j, hj⟩ := hex _ hiu
      exact le_antisymm (hle _ (Finset.orderEmbOfFin_mem _ _ _)).2
        (hj.symm.trans_le (σ.vertex.monotone (Fin.le_last j)))
  refine ⟨K, π, hK, fun v => h₀ ▸ hπ 0 v, fun v => h₂ ▸ hπ 2 v, fun v w hv => ?_, fun v w hv => ?_,
    fun σ => ?_, fun σ => ?_, fun σ => ?_, fun σ σ' => ?_⟩
  · obtain ⟨⟨l, u⟩, rfl⟩ := hc.2 v
    rw [← h₀]
    exact hlt _ _ (Fin.pos_iff_ne_zero.2 fun e => hv ⟨u, by rw [← h₀, ← e]; rfl⟩) _ _
  · obtain ⟨⟨l, u⟩, rfl⟩ := hc.2 v
    rw [← h₂]
    exact hlt _ _ (lt_of_le_of_ne (Fin.le_last l) fun e => hv ⟨u, by rw [← h₂, e]; rfl⟩) _ _
  · obtain ⟨s, i, l, hs, e, -⟩ := key σ
    exact e ▸ hs
  · obtain ⟨s, i, l, -, e, h, -⟩ := key σ
    exact e ▸ h
  · obtain ⟨s, i, l, -, -, -, e, e'⟩ := key σ
    rw [e, e', hπ, hπ]
  · obtain ⟨s, i, l, -, -, -, e₀, e₃⟩ := key σ
    obtain ⟨s', i', l', -, -, -, e₀', e₃'⟩ := key σ'
    rw [e₀, e₃, e₀', e₃']
    constructor <;> intro e
    · obtain ⟨h₁, rfl⟩ := Prod.ext_iff.1 (hc.1 (a₁ := (l.succ, i)) (a₂ := (l'.succ, i')) e)
      rw [Fin.succ_injective _ h₁]
    · obtain ⟨h₁, rfl⟩ := Prod.ext_iff.1 (hc.1 (a₁ := (l.castSucc, i)) (a₂ := (l'.castSucc, i')) e)
      rw [Fin.castSucc_injective _ h₁]

end FurtherTheorems.GeneralisedOrbifolds

end
