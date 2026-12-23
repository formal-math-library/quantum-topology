import Canon.Lemmas.InfinityCat.CoherentRelative

/-!
# Boundaries of coherent nerves as horns with one more face

A boundary `∂Δ[n + 2]` in the coherent nerve of a simplicial category is a horn `Λ[n + 2, 1]`
together with the face opposite to the vertex `1`.  The partial diagram of the horn and the
diagram of that face agree on the chains of paths on which both are defined.

## Main results

* `CoherentNerve.horn_le_boundary`: a horn is contained in the boundary.
* `CoherentNerve.faceValue_eq_app`: the face and the partial diagram of the horn agree.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory Opposite SSet

namespace CoherentNerve

/-- A horn is contained in the boundary of its simplex. -/
theorem horn_le_boundary.{w} {n : ℕ} (k : Fin (n + 1)) :
    (horn.{w} n k) ≤ boundary.{w} n := by
  intro m x hx
  rw [mem_horn_iff] at hx
  change ¬ Function.Surjective _
  intro hs
  exact hx (Set.eq_univ_of_forall fun i => Or.inl (hs i))

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {n : ℕ}
  (β : (∂Δ[n + 2] : SSet.{max u v}) ⟶ SimplicialNerve C)

/-- The horn `Λ[n + 2, 1]` of a boundary of the coherent nerve. -/
noncomputable def hornOfBoundary : (Λ[n + 2, 1] : SSet.{max u v}) ⟶ SimplicialNerve C :=
  Subcomplex.homOfLE (horn_le_boundary _) ≫ β

/-- The face opposite to the vertex `1` of a boundary of the coherent nerve, as a simplicial
functor. -/
noncomputable def midFace :
    EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 2)))) C :=
  yonedaEquiv (boundary.ι (1 : Fin (n + 3)) ≫ β)

/-- The monotone map that sends `1` to its predecessor and is inverse to the map that omits
`1`. -/
abbrev midRetraction (n : ℕ) : ULift.{v} (Fin (n + 3)) →o ULift.{v} (Fin (n + 2)) :=
  (SimplexCategory.σ (0 : Fin (n + 2))).toOrderHom.uliftMap

/-- The predecessor map at `0` is left inverse to the map that omits `1`. -/
theorem midRetraction_faceMap_aux (y : Fin (n + 2)) :
    (0 : Fin (n + 2)).predAbove ((1 : Fin (n + 3)).succAbove y) = y := by
  have h := congrArg (fun g : ⦋n + 1⦌ ⟶ ⦋n + 1⦌ => g.toOrderHom y)
    (SimplexCategory.δ_comp_σ_succ (i := (0 : Fin (n + 2))))
  exact h

/-- The map that omits `1` is inverse to the retraction away from `1`. -/
theorem faceMap_midRetraction (x : ULift.{v} (Fin (n + 3))) (hx : x ≠ ULift.up 1) :
    faceMap n 1 (midRetraction n x) = x := by
  obtain ⟨x⟩ := x
  have hx' : x ≠ 1 := fun h => hx (by rw [h])
  apply ULift.ext
  obtain ⟨y, rfl⟩ := Fin.exists_succAbove_eq hx'
  change (1 : Fin (n + 3)).succAbove ((0 : Fin (n + 2)).predAbove ((1 : Fin (n + 3)).succAbove y))
    = _
  exact congrArg _ (midRetraction_faceMap_aux y)

/-- The retraction away from `1` is left inverse to the map that omits `1`. -/
theorem midRetraction_faceMap (x : ULift.{v} (Fin (n + 2))) :
    midRetraction n (faceMap n 1 x) = x := by
  exact ULift.ext _ _ (midRetraction_faceMap_aux x.down)

/-- On a chain of paths that avoids `1` and `c ≠ 1`, the collapsed simplex at `c` of the horn
takes the value of the face opposite to `1`. -/
theorem chainValue_midFace {c : Fin (n + 3)} (hc : c ≠ 1) {a b : ULift.{v} (Fin (n + 3))}
    {d : SimplexCategoryᵒᵖ} (s : (Chains a b).obj d)
    (h : s ∈ (Chains.avoid (ULift.up c) a b).obj d)
    (h' : s ∈ (Chains.avoid (ULift.up 1) a b).obj d) :
    chainValue (midFace β) d ⟨midRetraction n a, midRetraction n b,
        Chains.push (midRetraction n) s⟩ =
      chainValue (hornCollapse (hornOfBoundary β) c hc) d ⟨a, b, s⟩ := by
  obtain ⟨c', rfl⟩ := Fin.exists_succAbove_eq hc
  obtain ⟨k', hk'⟩ := exists_ne c'
  have hk'' : k' ∉ ({c'} : Finset (Fin (n + 2))) := by simpa using hk'
  let e : ⦋n + 1⦌ ⟶ ⦋n + 1⦌ := SimplexCategory.Hom.mk (skipTo k' {c'} hk'')
  let f : ⦋n + 1⦌ ⟶ ⦋n + 2⦌ := e ≫ SimplexCategory.δ 1
  have hf : ∀ i, f.toOrderHom i ≠ (1 : Fin (n + 3)).succAbove c' := fun i h0 =>
    skipTo_ne k' {c'} hk'' (Finset.mem_singleton_self _) i
      (Fin.succAbove_right_injective h0)
  have hfix : ∀ i, ∀ x ∈ (s.obj i).I,
      faceMap n 1 (e.toOrderHom.uliftMap (midRetraction n x)) = x := by
    intro i x hx
    have hx1 : x ≠ ULift.up 1 := fun h0 => h' i (h0 ▸ hx)
    have hne : (midRetraction n x).down ∉ ({c'} : Finset (Fin (n + 2))) := by
      rw [Finset.mem_singleton]
      intro h0
      apply h i
      convert hx using 1
      rw [← faceMap_midRetraction x hx1]
      exact ULift.ext _ _ (congrArg (1 : Fin (n + 3)).succAbove h0.symm)
    rw [show e.toOrderHom.uliftMap (midRetraction n x) = midRetraction n x from
      ULift.ext _ _ (skipTo_of_notMem k' {c'} hk'' hne)]
    exact faceMap_midRetraction x hx1
  have hfix' : ∀ i, ∀ x ∈ ((Chains.push (midRetraction n) s).obj i).I,
      e.toOrderHom.uliftMap x = x := by
    intro i x hx
    rw [Chains.push_obj] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    have := congrArg (midRetraction n) (hfix i y hy)
    rwa [midRetraction_faceMap] at this
  have e1 : (SimplicialNerve C).map e.op (midFace β) =
      (hornOfBoundary β).app _ (hornSimplex 1 f _ hc hf) := by
    refine (NatTrans.naturality_apply (boundary.ι (1 : Fin (n + 3)) ≫ β) e.op
      (stdSimplex.objEquiv.symm (𝟙 _))).symm.trans ?_
    exact congrArg (β.app _) (Subtype.ext rfl)
  rw [← Chains.sigma_push_eq e.toOrderHom.uliftMap (Chains.push (midRetraction n) s) hfix',
    ← chainValue_map, e1, ← map_hornCollapse (hornOfBoundary β) _ hc f hf, chainValue_map]
  refine congrArg (chainValue (hornCollapse (hornOfBoundary β) _ hc) d) ?_
  refine Chains.sigma_mk_eq s _ (hfix 0 a (s.obj 0).left) (hfix 0 b (s.obj 0).right) fun i => ?_
  rw [Chains.push_obj, Chains.push_obj, Set.image_image]
  exact (Set.image_congr (hfix i)).trans (Set.image_id _)

/-- The face opposite to `1` has the objects of the horn. -/
theorem midFace_obj (a : ULift.{v} (Fin (n + 3))) (ha : a ≠ ULift.up 1) :
    (midFace β).obj ⟨midRetraction n a⟩ = hornObj (hornOfBoundary β) a := by
  obtain ⟨c, hc⟩ : ∃ c : Fin (n + 3), c ≠ 1 ∧ c ≠ a.down := by
    by_cases h : a.down = 0
    · exact ⟨Fin.last _, by simp [Fin.ext_iff], by rw [h]; simp⟩
    · exact ⟨0, by simp, Ne.symm h⟩
  have hca : a ≠ ULift.up c := fun h => hc.2 (by rw [h])
  have h := chainValue_midFace β hc.1 (Chains.id a (op ⦋0⦌))
    (fun i hi => hca (Set.mem_singleton_iff.1 (by rwa [← Chains.id_obj a _ i])).symm)
    (fun i hi => ha (Set.mem_singleton_iff.1 (by rwa [← Chains.id_obj a _ i])).symm)
  exact (congrArg Sigma.fst h).trans (hornCollapse_obj (hornOfBoundary β) c hc.1 a hca)

/-- The value of the face opposite to `1` on a chain of paths between vertices other than `1`,
the chain being read in the simplex of the face. -/
noncomputable def faceValue {a b : ULift.{v} (Fin (n + 3))} (ha : a ≠ ULift.up 1)
    (hb : b ≠ ULift.up 1) (d : SimplexCategoryᵒᵖ) (s : (Chains a b).obj d) :
    (sHom (hornObj (hornOfBoundary β) a) (hornObj (hornOfBoundary β) b)).obj d :=
  sCast (midFace_obj β a ha) (midFace_obj β b hb)
    (((midFace β).map ⟨midRetraction n a⟩ ⟨midRetraction n b⟩).app d
      (Chains.push (midRetraction n) s))

/-- The value of the face commutes with the simplicial operators. -/
theorem faceValue_map {a b : ULift.{v} (Fin (n + 3))} (ha : a ≠ ULift.up 1)
    (hb : b ≠ ULift.up 1) {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d') (s : (Chains a b).obj d) :
    faceValue β ha hb d' ((Chains a b).map θ s) =
      (sHom _ _).map θ (faceValue β ha hb d s) := by
  refine Eq.trans ?_ (sCast_map _ _ θ _).symm
  exact congrArg (sCast _ _)
    (NatTrans.naturality_apply ((midFace β).map ⟨midRetraction n a⟩ ⟨midRetraction n b⟩) θ
      (Chains.push (midRetraction n) s))

/-- The value of the face commutes with composition. -/
theorem faceValue_comp {a e b : ULift.{v} (Fin (n + 3))} (ha : a ≠ ULift.up 1)
    (he : e ≠ ULift.up 1) (hb : b ≠ ULift.up 1) {d : SimplexCategoryᵒᵖ}
    (s : (Chains a e).obj d) (u : (Chains e b).obj d) :
    faceValue β ha hb d (Chains.comp s u) =
      sComp (faceValue β ha he d s) (faceValue β he hb d u) := by
  unfold faceValue
  rw [sComp_sCast]
  refine congrArg (sCast _ _) ?_
  rw [← map_app_chainsComp]
  refine congrArg _ (Chains.ext fun i => ?_)
  rw [Chains.push_obj, Chains.comp_obj, Chains.comp_obj, Chains.push_obj, Chains.push_obj,
    Set.image_union]

/-- The face and the partial diagram of the horn agree on the chains on which both are
defined. -/
theorem faceValue_eq_app {a b : ULift.{v} (Fin (n + 3))} (ha : a ≠ ULift.up 1)
    (hb : b ≠ ULift.up 1) {d : SimplexCategoryᵒᵖ} (s : (Chains a b).obj d)
    (c : ULift.{v} (Fin (n + 3))) (hc : c ≠ ULift.up 1)
    (h : s ∈ (Chains.avoid c a b).obj d)
    (h' : s ∈ (Chains.avoid (ULift.up 1) a b).obj d) :
    faceValue β ha hb d s =
      (HornDiagram.ofHorn (hornOfBoundary β)).app a b d s c hc h :=
  sCast_eq_of_sigma_eq _ _ _ _ _ _
    (chainValue_midFace β (fun h0 => hc (ULift.ext _ _ h0)) s h h')

end CoherentNerve
