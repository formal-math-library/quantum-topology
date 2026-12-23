/-
Normalised vectors at the singular edges of a shadow.
-/
import Canon.Lemmas.FurtherNotions.SymbolWeight.Scaling
import Canon.Lemmas.StatementNotions.ShadowCircles.Weight
import Canon.Lemmas.StatementNotions.ShadowLinks.WithoutMultiplicities

/-!
# Normalised vectors at the edges of a shadow

Where the multiplicity spaces at the singular edges are lines, the contraction of a colouring is the
product of the 6j-symbols of any vectors that pair to `1` along every edge and at every vertex of
valence two.  Such vectors exist if no circle edge permutes its sheets: vectors that are normalised
along the edges are rescaled from vertex to vertex, up to one vertex of each circle, and there the
value is the trace on a line.

## Main results

* `FurtherNotions.SymbolWeight.exists_vectors`: the vectors exist.
* `FurtherNotions.SymbolWeight.contraction_eq_finprod`: the contraction is the product of their symbols.
-/

open CategoryTheory MonoidalCategory TensorCat TensorCat.Shadow TensorNetwork

noncomputable section

namespace FurtherNotions.SymbolWeight

open Geometry Geometry.SimplicialComplex FurtherTheory FurtherTheory.ShadowFrames StatementNotions
  StatementNotions.ShadowCircles StatementNotions.ShadowLinks

universe w v u

variable {ι : Type*} {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {k : Type w} [Field k] [Linear k C] {θ : 𝟭 C ≅ 𝟭 C}
  {V : ι → C} {r : ι → k} [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C]

omit [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C] [Linear k C] in
/-- A vector that becomes zero when it is moved to equal legs is zero. -/
theorem recast_eq_zero {x y z x' y' z' : ι × Bool} (hx : x = x') (hy : y = y') (hz : z = z')
    {f : multiplicitySpace V x y z} (hf : (recast V f : multiplicitySpace V x' y' z') = 0) :
    f = 0 := by
  subst hx hy hz
  rwa [recast_self] at hf

/-- In spaces of dimension at most one, nonzero vectors of two opposite germs have a nonzero
pairing. -/
theorem multiplicityPairing_ne_zero {x y z : ι × Bool}
    (h : Module.finrank k (multiplicitySpace V x y z) ≤ 1) {f : multiplicitySpace V x y z}
    (hf : f ≠ 0) {g : multiplicitySpace V (negLeg z) (negLeg y) (negLeg x)} (hg : g ≠ 0) :
    multiplicityPairing k θ V f g ≠ 0 := by
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  intro h0
  obtain ⟨b', hb, -⟩ := exists_dual_multiplicityPairing V k θ
    (Module.finBasis k (multiplicitySpace V x y z))
  refine hg ?_
  rw [← hb.2 g]
  refine Finset.sum_eq_zero fun i _ => ?_
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one
    (h.antisymm (Module.finrank_pos_iff.2 ⟨f, 0, hf⟩)) hf
    (Module.finBasis k (multiplicitySpace V x y z) i)
  rw [← hc, map_smul, LinearMap.smul_apply, ← multiplicityPairing_eq_pairForm, h0, smul_zero,
    zero_smul]

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E] {T : SimplicialComplex ℝ E}
  {ε : T.RegionOrientation} {F : T.GermFrame} {col : Finset E → ι}

omit [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C] in
/-- Scalars at the ends of the edges come out at the germs. -/
theorem germVectorOf_smul (t : E → E → k) (u : ∀ e, firstSpace V ε F col e)
    (u' : ∀ e, secondSpace V ε F col e) (w x : E) :
    germVectorOf k V r ε F col (fun e => t e.1.1 e.1.2 • u e) (fun e => t e.1.2 e.1.1 • u' e) w x =
      t w x • germVectorOf k V r ε F col u u' w x := by
  unfold germVectorOf
  split_ifs with h h'
  · rfl
  · rw [(isLinearMap_recast V).map_smul, (isLinearMap_relist V k r _ _ _).map_smul]
  · rw [smul_zero]

/-- Scalars at the germs of a vertex of valence two come out of its value. -/
theorem pairValueOf_smul (t : E → E → k) (vec : ∀ w x, germSpace V ε F col w x) (w : E) :
    pairValueOf k θ V ε F col (fun w x => t w x • vec w x) w =
      t w (F.pairNumbering w 0) * t w (F.pairNumbering w 1) * pairValueOf k θ V ε F col vec w := by
  rw [pairValueOf, (isLinearMap_recast V).map_smul, multiplicityPairing_eq_pairForm, map_smul,
    map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← multiplicityPairing_eq_pairForm,
    mul_left_comm, ← mul_assoc]
  rfl

variable (hθ : IsRibbon θ) (h : ∀ i, θ.hom.app (V i) = r i ^ 2 • 𝟙 (V i)) (hr : ∀ i, r i ≠ 0)
  {u : ∀ e, firstSpace V ε F col e} {u' : ∀ e, secondSpace V ε F col e}
  (hu : ∀ e, multiplicityPairing k θ V (u e) (u' e) = 1)

include hθ h hr hu

/-- Vectors that pair to `1` along the edges are not zero. -/
theorem germVectorOf_ne_zero {w x : E} (hx : T.IsSingularEdge w x) :
    germVectorOf k V r ε F col u u' w x ≠ 0 := by
  by_cases h' : F.isFirst w x
  · intro h0
    have e := hu ⟨(w, x), hx, h'⟩
    rw [← germVectorOf_first (k := k) (r := r) u u', h0, multiplicityPairing_eq_pairForm] at e
    simp at e
  · have hx' := isSingularEdge_symm hx
    have h'' : F.isFirst x w := not_not.1 fun hn => h' ((F.isFirst_spec _ _ hx).2 hn)
    intro h0
    have hi := injective_revListing (F.side_spec _ _ hx').1
    have e := congrArg (relist k V r (germLeg ε col w x) (F.side w x)
      ![F.side x w 2, F.side x w 1, F.side x w 0])
      ((germVectorOf_second (k := k) (r := r) u u' ⟨(x, w), hx', h''⟩).symm.trans h0)
    rw [relist_relist hθ h hr _ hi (F.side_spec _ _ hx).1 hi
      (fun i => (range_revListing _).symm.subset (side_mem_swap F F hx i)) fun i => ?_, relist_self,
      (isLinearMap_relist V k r _ _ _).map_zero] at e
    · have l := germLeg_second (ε := ε) (col := col) (F := F) ⟨(x, w), hx', h''⟩
      have e' := hu ⟨(x, w), hx', h''⟩
      rw [recast_eq_zero (l 2).symm (l 1).symm (l 0).symm e, multiplicityPairing_eq_pairForm,
        map_zero] at e'
      exact zero_ne_one e'
    · obtain ⟨j, hj⟩ := (range_revListing (F.side x w)).subset ⟨i, rfl⟩
      exact hj ▸ side_mem_swap F F hx' j

/-- The values round a circle that keeps its sheets have the product `1`. -/
theorem finprod_nodeValue_eq_one (hd : ∀ e, Module.finrank k (firstSpace V ε F col e) = 1)
    (hT : T.faces.Finite)
    (hval : ∀ w x, T.IsSingularEdge w x → (T.branches w).ncard = 2 ∨ (T.branches w).ncard = 4)
    (hcol : ∀ u s t, T.SameCorner u s t → col s = col t) (hs : KeepsSheets T) {w : E}
    (hw : OnCircleEdge T w) :
    ∏ᶠ n : {n : Nodes T // nodePoint n ∈ singularComponent T w},
      nodeValue k θ V ε F col (germVectorOf k V r ε F col u u') n = 1 := by
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  have := finite_nodes hT
  have := finite_firstEnds hT F
  let _ := Fintype.ofFinite (PartEdge F (singularComponent T w))
  obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (s := T.branches w) (by rw [hw w .refl]; decide)
  have hK : singularComponent T w ∈ circleEdges T := ⟨w, ⟨x, hx⟩, rfl, hw⟩
  have hA := isPart_of_mem_circleEdges hK
  obtain ⟨n, c, hc⟩ := exists_circle_of_mem_circleEdges hT F hK fun y hy z a b hyz ha hab =>
    eq_of_keepsSheets hs (fun v hv => hw v (.trans hy hv)) hyz ha hab
  choose b' hb _ using fun e : FirstEnds F => exists_dual_multiplicityPairing V k θ
    (Module.finBasis k (firstSpace V ε F col e))
  have e₁ := partFactor_eq_sum (r := r) hA hval (κ := fun _ => Unit) (fun e _ => u e.1)
    (fun e _ => u' e.1) fun e => isDualPair_unit (hb e.1) (hd e.1).le
      ((multiplicityPairing_eq_pairForm ..).symm.trans (hu e.1))
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : FirstEnds F, e₀.1.1 ∈ singularComponent T w := by
    by_cases hF : F.isFirst w x
    · exact ⟨⟨(w, x), hx, hF⟩, .refl⟩
    · exact ⟨⟨(x, w), isSingularEdge_symm hx,
        not_not.1 fun hn => hF ((F.isFirst_spec _ _ hx).2 hn)⟩, .single hx⟩
  rw [Fintype.sum_unique, ← hc, c.partFactor_eq_finrank hθ h hr hT hval hcol F,
    ← c.finrank_germSpace hθ h hr F hcol e₀.2.1 (hc.symm.subset he₀), hd e₀, Nat.cast_one] at e₁
  rw [← hc] at hA ⊢
  refine Eq.trans (finprod_congr fun n => ?_) e₁.symm
  exact nodeValue_onPart hA (fun e he => (onPart_of_mem (fun e => u e.1) ⟨e, he⟩).symm)
    (fun e he => (onPart_of_mem (fun e => u' e.1) ⟨e, he⟩).symm) n.2

omit hu

omit u u' in
/-- The spaces of the two germs of an edge have the same dimension. -/
theorem finrank_germSpace_swap {w x : E} (hx : T.IsSingularEdge w x) :
    Module.finrank k (germSpace V ε F col x w) = Module.finrank k (germSpace V ε F col w x) := by
  have l := fun j => germLeg_swap ε col (isOrderedFace_side F hx j)
  rw [← finrank_opposite k V (germLeg ε col w x _), ← l, ← l, ← l]
  refine finrank_listing hθ h hr (germLeg ε col x w)
    (q := ![F.side w x 2, F.side w x 1, F.side w x 0]) (F.side_spec _ _ (isSingularEdge_symm hx)).1
    (injective_revListing (F.side_spec _ _ hx).1) ((Set.Subset.antisymm ?_ ?_).trans
      (range_revListing _).symm)
  · rintro _ ⟨j, rfl⟩
    exact side_mem_swap F F (isSingularEdge_symm hx) j
  · rintro _ ⟨j, rfl⟩
    exact side_mem_swap F F hx j

variable (hT : T.faces.Finite)
  (hval : ∀ w x, T.IsSingularEdge w x → (T.branches w).ncard = 2 ∨ (T.branches w).ncard = 4)

include hT hval

omit u u' in
/-- **Normalised vectors.**  If the multiplicity spaces at the singular edges are lines and no circle
edge permutes its sheets, there are vectors at the ends of the edges that pair to `1` along every
edge and at every vertex of valence two. -/
theorem exists_vectors (hcol : ∀ u s t, T.SameCorner u s t → col s = col t) (hs : KeepsSheets T)
    (hd : ∀ e, Module.finrank k (firstSpace V ε F col e) = 1) :
    ∃ (u : ∀ e, firstSpace V ε F col e) (u' : ∀ e, secondSpace V ε F col e),
      (∀ e, germPairing k hθ V (u e) (u' e) = 1) ∧
        ∀ w, numberAt k hθ V ε F col (germVectorOf k V r ε F col u u') (.inl w) = 1 := by
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  have := finite_nodes hT
  have hd' : ∀ w x, T.IsSingularEdge w x → Module.finrank k (germSpace V ε F col w x) = 1 := by
    intro w x hx
    by_cases hF : F.isFirst w x
    · exact hd ⟨(w, x), hx, hF⟩
    · exact (finrank_germSpace_swap hθ h hr (isSingularEdge_symm hx)).trans
        (hd ⟨(x, w), isSingularEdge_symm hx, not_not.1 fun hn => hF ((F.isFirst_spec _ _ hx).2 hn)⟩)
  choose b' _ hb using fun e : FirstEnds F => exists_dual_multiplicityPairing V k θ
    (Module.finBasis k (firstSpace V ε F col e))
  let i : ∀ e : FirstEnds F, Fin (Module.finrank k (firstSpace V ε F col e)) := fun e =>
    ⟨0, (hd e).symm ▸ one_pos⟩
  let u : ∀ e, firstSpace V ε F col e := fun e => Module.finBasis k _ (i e)
  let u' : ∀ e, secondSpace V ε F col e := fun e => b' e (i e)
  have hu : ∀ e, multiplicityPairing k θ V (u e) (u' e) = 1 := fun e =>
    ((hb e (i e) _).2 rfl (i e)).trans (if_pos rfl)
  have : Finite {w | (T.branches w).ncard = 2} :=
    Finite.of_injective (Sum.inl : _ → Nodes T) Sum.inl_injective
  have hq : ∀ w, (T.branches w).ncard = 2 →
      pairValueOf k θ V ε F col (germVectorOf k V r ε F col u u') w ≠ 0 := fun w hw => by
    have hp := fun i => (F.pair_spec w hw).1.subset ⟨i, rfl⟩
    have l := germLeg_pairNumbering ε F hcol hw
    exact multiplicityPairing_ne_zero (hd' _ _ (hp 0)).le
      (germVectorOf_ne_zero hθ h hr hu (hp 0)) fun h0 =>
        germVectorOf_ne_zero hθ h hr hu (hp 1) (recast_eq_zero (l 2) (l 1) (l 0) h0)
  obtain ⟨t, b, ht, ht', hb⟩ := exists_scaling (R := T.IsSingularEdge)
    (fun _ _ => isSingularEdge_symm) (fun x hx => hx.1 rfl)
    (Set.toFinite {w | (T.branches w).ncard = 2}) hq
  have hv : ∀ e, multiplicityPairing k θ V (t e.1.1 e.1.2 • u e) (t e.1.2 e.1.1 • u' e) = 1 :=
    fun e => by
      rw [multiplicityPairing_eq_pairForm, map_smul, map_smul, LinearMap.smul_apply,
        ← multiplicityPairing_eq_pairForm, hu, smul_smul, ht, one_smul]
  have key : ∀ w, (T.branches w).ncard = 2 → b w ≠ w →
      pairValueOf k θ V ε F col (germVectorOf k V r ε F col (fun e => t e.1.1 e.1.2 • u e)
        fun e => t e.1.2 e.1.1 • u' e) w = 1 := fun w hw hbw => by
    have hp := fun i => (F.pair_spec w hw).1.subset ⟨i, rfl⟩
    rw [show germVectorOf k V r ε F col _ _ = _ from funext₂ (germVectorOf_smul t u u'),
      pairValueOf_smul]
    exact ht' w hw hbw _ _ ((injective_of_range_ncard _ (F.pair_spec w hw).1 hw).ne zero_ne_one)
      (hp 0) (hp 1)
  refine ⟨_, _, fun e => (germPairing_eq k hθ V _ _).trans (hv e), fun ⟨w, hw⟩ =>
    (numberAt_eq_nodeValue hθ F _ _).trans ?_⟩
  by_cases hbw : b w = w
  · have hc : OnCircleEdge T w := fun x hx => (hb w x hx).2 (by rw [hbw]; exact hw)
    have e := finprod_nodeValue_eq_one hθ h hr hv hd hT hval hcol hs hc
    rw [finprod_eq_single _ ⟨.inl ⟨w, hw⟩, .refl⟩] at e
    · exact e
    rintro ⟨⟨x, hx⟩ | ⟨x, hx⟩, hxw⟩ hne
    · refine key x hx fun hbx => hne ?_
      obtain rfl : x = w := hbx.symm.trans ((hb w x hxw).1.trans hbw)
      rfl
    · have := hc x hxw
      omega
  · exact key w hw hbw

omit h hr in
/-- **The contraction is a product of 6j-symbols**, if the multiplicity spaces at the singular edges
have dimension at most one: of those of any normalised vectors. -/
theorem contraction_eq_finprod (hd : ∀ e, Module.finrank k (firstSpace V ε F col e) ≤ 1)
    (hu : ∀ e, germPairing k hθ V (u e) (u' e) = 1)
    (hp : ∀ w, numberAt k hθ V ε F col (germVectorOf k V r ε F col u u') (.inl w) = 1) :
    contraction k hθ V r ε F col =
      ∏ᶠ w, numberAt k hθ V ε F col (germVectorOf k V r ε F col u u') (.inr w) := by
  simp only [germPairing_eq, numberAt_eq_nodeValue] at hu hp
  rw [contraction_eq, vertexEdgeFactor_eq_finprod θ hT hval F u u' (fun e => ⟨hd e, hu e⟩)
    fun w hw => hp ⟨w, hw⟩]
  rfl

end FurtherNotions.SymbolWeight

end
