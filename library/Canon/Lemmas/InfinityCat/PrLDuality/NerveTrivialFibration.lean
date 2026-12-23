import Canon.Lemmas.InfinityCat.PrLDuality.NerveBoundary

/-!
# Trivial fibrations of coherent nerves

A simplicial functor that is surjective on objects and whose maps of mapping objects are trivial
fibrations gives a trivial fibration of coherent nerves: a boundary over a simplex is a partial
diagram over a diagram, and one lifting against the boundary of the cube of chains from the first
to the last vertex completes it (Lurie, *Higher topos theory*, 1.1.5.10 and 2.2.5.1).

## Main results

* `CoherentNerve.rlp_monomorphisms_mapOfEnriched`.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory Opposite SSet MorphismProperty

namespace CoherentNerve

variable {C D : Type u} [Category.{v} C] [SimplicialCategory C] [Category.{v} D]
  [SimplicialCategory D] (G : EnrichedFunctor SSet.{v} C D) {n : ℕ}
  (β : (∂Δ[n + 2] : SSet.{max u v}) ⟶ SimplicialNerve C)
  (τ : (Δ[n + 2] : SSet.{max u v}) ⟶ SimplicialNerve D)

omit β τ in
/-- A vertex of a coherent nerve is the image of its object. -/
theorem eq_ofNerve_zero {E : Type u} [Category.{v} E] [SimplicialCategory E]
    (S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 1))) E) :
    S = (ofNerve E).app (op ⦋0⦌) (nerveEquiv.symm (S.obj ⟨ULift.up 0⟩)) := by
  refine enrichedFunctor_ext_of_sigma fun i j d s => ?_
  obtain ⟨⟨a⟩⟩ := i
  obtain ⟨⟨b⟩⟩ := j
  obtain rfl : a = 0 := Subsingleton.elim (α := Fin 1) _ _
  obtain rfl : b = 0 := Subsingleton.elim (α := Fin 1) _ _
  obtain rfl := Chains.eq_id s
  exact Eq.trans
    (congrArg (fun p => (⟨_, _, p⟩ : Σ X Y : E, (sHom X Y).obj d))
      (map_app_chainsId S (ULift.up 0) d))
    (congrArg (fun p => (⟨_, _, p⟩ : Σ X Y : E, (sHom X Y).obj d))
      (map_app_chainsId ((ofNerve E).app (op ⦋0⦌) (nerveEquiv.symm (S.obj ⟨ULift.up 0⟩)))
        (ULift.up 0) d).symm)

/-- The horn of a boundary over a simplex lies over the simplex. -/
theorem hornOfBoundary_comp (hτ : β ≫ mapOfEnriched G = ∂Δ[n + 2].ι ≫ τ) :
    hornOfBoundary β ≫ mapOfEnriched G = Λ[n + 2, 1].ι ≫ τ :=
  (Category.assoc _ _ _).trans
    ((congrArg (Subcomplex.homOfLE (horn_le_boundary _) ≫ ·) hτ).trans rfl)

/-- The face opposite to `1` of a boundary over a simplex lies over the diagram of the
simplex. -/
theorem map_app_faceValue (hτ : β ≫ mapOfEnriched G = ∂Δ[n + 2].ι ≫ τ)
    {a b : ULift.{v} (Fin (n + 3))} (ha : a ≠ ULift.up 1) (hb : b ≠ ULift.up 1)
    (d : SimplexCategoryᵒᵖ) (s : (Chains a b).obj d)
    (h : s ∈ (Chains.avoid (ULift.up 1) a b).obj d) :
    (G.map (hornObj (hornOfBoundary β) a) (hornObj (hornOfBoundary β) b)).app d
        (faceValue β ha hb d s) =
      (Diagram.ofBase G (hornOfBoundary β) τ (hornOfBoundary_comp G β τ hτ)).app a b d s := by
  have h1 : (mapOfEnriched G).app (op ⦋n + 1⦌) (midFace β) =
      (SimplicialNerve D).map (SimplexCategory.δ (1 : Fin (n + 3))).op (SSet.yonedaEquiv τ) := by
    have h2 := congrArg (fun φ => SSet.yonedaEquiv (boundary.ι (1 : Fin (n + 3)) ≫ φ)) hτ
    simp only [boundary.ι_ι_assoc] at h2
    rw [← Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp] at h2
    exact h2.trans ((congrArg (τ.app _) (yonedaEquiv_map _)).trans
      (app_objEquiv_symm τ _))
  refine (map_app_sCast G _ _ _).trans (sCast_eq_of_sigma_eq _ _ _ _ _ _ ?_)
  let S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin (n + 3)))) D :=
    SSet.yonedaEquiv τ
  refine (congrArg (fun x => chainValue x d ⟨midRetraction n a, midRetraction n b,
    Chains.push (midRetraction n) s⟩) h1).trans ?_
  refine (chainValue_map S (SimplexCategory.δ (1 : Fin (n + 3))) d _).trans ?_
  refine Eq.trans (congrArg (chainValue S d) ?_) (rfl : chainValue S d ⟨a, b, s⟩ = _)
  refine Chains.sigma_mk_eq s _ (faceMap_midRetraction a ha) (faceMap_midRetraction b hb)
    fun i => ?_
  rw [Chains.push_obj, Chains.push_obj, Set.image_image]
  exact (Set.image_congr fun x hx => faceMap_midRetraction x fun h0 => h i (h0 ▸ hx)).trans
    (Set.image_id _)

/-- A boundary of dimension at least two over a simplex of the coherent nerves fills, when the
maps of mapping objects are trivial fibrations. -/
theorem exists_boundary_fill (hG : ∀ X Y : C, (monomorphisms SSet.{v}).rlp (G.map X Y))
    (hτ : β ≫ mapOfEnriched G = ∂Δ[n + 2].ι ≫ τ) :
    ∃ σ : Δ[n + 2] ⟶ SimplicialNerve C, ∂Δ[n + 2].ι ≫ σ = β ∧ σ ≫ mapOfEnriched G = τ := by
  classical
  set J := ULift.{v} (Fin (n + 3))
  let z : J := ULift.up 0
  let k : J := ULift.up 1
  let t : J := ULift.up (Fin.last (n + 2))
  have hz : ∀ x : J, z ≤ x := fun x => Fin.zero_le x.down
  have ht : ∀ x : J, x ≤ t := fun x => Fin.le_last x.down
  have hzk : z < k := (Fin.zero_lt_one : (0 : Fin (n + 3)) < 1)
  have hkt : k < t := by
    change (1 : Fin (n + 3)) < Fin.last _
    rw [Fin.lt_def]
    simp
  have hσ₀ := hornOfBoundary_comp G β τ hτ
  let P := HornDiagram.ofHorn (hornOfBoundary β)
  let T := Diagram.ofBase G (hornOfBoundary β) τ hσ₀
  have hPT := map_app_ofHorn G (hornOfBoundary β) τ hσ₀
  let B := Chains.innerBox z k t
  obtain ⟨g, hg₁, hg₂⟩ := P.exists_boxMap (w := k) (z := z) (o := z) (t := t) hzk.ne hkt.ne'
    le_rfl B (fun d s hs => hs.imp (fun ⟨c, _, _, hc, h⟩ => ⟨c, hc, h⟩) id)
  have hface : ∀ (d : SimplexCategoryᵒᵖ) (s : (Chains z t).obj d) (hs : s ∈ B.obj d),
      s ∈ (Chains.avoid k z t).obj d →
        g.app d ⟨s, hs⟩ = faceValue β hzk.ne hkt.ne' d s := by
    intro d s hs hsk
    rcases id hs with ⟨c, hzc, hct, hck, h⟩ | ⟨e, hze, het, he⟩
    · rw [hg₁ d s hs c hck h, faceValue_eq_app β hzk.ne hkt.ne' s c hck h hsk]
    · have hek : e ≠ k := fun h0 => hsk 0 (h0 ▸ he 0)
      rw [hg₂ d s hs e hze het he]
      conv_rhs => rw [← Chains.comp_cutLeft_cutRight hze.le het.le s he]
      have hsk' := hsk
      rw [← Chains.comp_cutLeft_cutRight hze.le het.le s he] at hsk'
      rw [faceValue_comp β hzk.ne hek hkt.ne']
      unfold HornDiagram.throughApp
      rw [faceValue_eq_app β hzk.ne hek _ t hkt.ne' (Chains.mem_avoid_of_lt het _)
          (Chains.mem_avoid_of_comp_left hsk'),
        faceValue_eq_app β hek hkt.ne' _ z hzk.ne (Chains.mem_avoid_of_gt hze _)
          (Chains.mem_avoid_of_comp_right hsk')]
  -- the map on the whole boundary of the cube
  let val : ∀ d (s : (Chains z t).obj d), s ∈ (B ⊔ Chains.avoid k z t).obj d →
      (sHom (hornObj (hornOfBoundary β) z) (hornObj (hornOfBoundary β) t)).obj d :=
    fun d s hs => if h : s ∈ (Chains.avoid k z t).obj d then faceValue β hzk.ne hkt.ne' d s
      else g.app d ⟨s, hs.resolve_right h⟩
  have hval₁ : ∀ d s (hs : s ∈ B.obj d), val d s (Or.inl hs) = g.app d ⟨s, hs⟩ := by
    intro d s hs
    by_cases h : s ∈ (Chains.avoid k z t).obj d
    · exact (dif_pos h).trans (hface d s hs h).symm
    · exact dif_neg h
  have hval₂ : ∀ d s (h : s ∈ (Chains.avoid k z t).obj d),
      val d s (Or.inr h) = faceValue β hzk.ne hkt.ne' d s := fun d s h => dif_pos h
  let g' : ((B ⊔ Chains.avoid k z t : (Chains z t).Subcomplex) : SSet.{v}) ⟶
      sHom (hornObj (hornOfBoundary β) z) (hornObj (hornOfBoundary β) t) :=
    { app := fun d => ↾(fun s => val d s.1 s.2)
      naturality := fun d d' θ => by
        ext ⟨s, hs⟩
        change val d' ((Chains z t).map θ s) ((B ⊔ Chains.avoid k z t).map θ hs) =
          (sHom _ _).map θ (val d s hs)
        rcases hs with hs | hs
        · rw [hval₁ d s hs]
          exact (hval₁ d' _ (B.map θ hs)).trans (NatTrans.naturality_apply g θ ⟨s, hs⟩)
        · rw [hval₂ d s hs]
          exact (hval₂ d' _ ((Chains.avoid k z t).map θ hs)).trans (faceValue_map β _ _ θ s) }
  let τ' : Chains z t ⟶ sHom (G.obj (hornObj (hornOfBoundary β) z))
      (G.obj (hornObj (hornOfBoundary β) t)) :=
    { app := fun d => ↾(T.app z t d)
      naturality := fun d d' θ => by
        ext s
        exact T.app_map z t θ s }
  have hsq : g' ≫ G.map _ _ = (B ⊔ Chains.avoid k z t).ι ≫ τ' := by
    ext d ⟨s, hs⟩
    change (G.map _ _).app d (val d s hs) = T.app z t d s
    rcases hs with hs | hs
    · rw [hval₁ d s hs]
      rcases id hs with ⟨c, _, _, hck, h⟩ | ⟨e, hze, het, he⟩
      · rw [hg₁ d s hs c hck h, hPT]
      · rw [hg₂ d s hs e hze het he]
        unfold HornDiagram.throughApp
        rw [map_app_sComp, hPT, hPT, ← T.app_comp, Chains.comp_cutLeft_cutRight _ _ s he]
    · rw [hval₂ d s hs]
      exact map_app_faceValue G β τ hτ _ _ d s hs
  have := hG (hornObj (hornOfBoundary β) z) (hornObj (hornOfBoundary β) t)
    (B ⊔ Chains.avoid k z t).ι (monomorphisms.infer_property _)
  have sq : CommSq g' (B ⊔ Chains.avoid k z t).ι (G.map _ _) τ' := ⟨hsq⟩
  have hφB : ∀ d s (hs : s ∈ B.obj d), sq.lift.app d s = g.app d ⟨s, hs⟩ := fun d s hs =>
    (congrArg (fun ψ : ((B ⊔ Chains.avoid k z t : (Chains z t).Subcomplex) : SSet.{v}) ⟶ _ =>
      ψ.app d ⟨s, Or.inl hs⟩) sq.fac_left).trans (hval₁ d s hs)
  have hφk : ∀ d s (hs : s ∈ (Chains.avoid k z t).obj d),
      sq.lift.app d s = faceValue β hzk.ne hkt.ne' d s := fun d s hs =>
    (congrArg (fun ψ : ((B ⊔ Chains.avoid k z t : (Chains z t).Subcomplex) : SSet.{v}) ⟶ _ =>
      ψ.app d ⟨s, Or.inr hs⟩) sq.fac_left).trans (hval₂ d s hs)
  have hmemB : ∀ {d} (s : (Chains z t).obj d) (c : J), c ≠ k →
      s ∈ (Chains.avoid c z t).obj d → s ∈ B.obj d := fun s c hc h =>
    Or.inl ⟨c, lt_of_le_of_ne (hz c) (fun e => h 0 (e ▸ (s.obj 0).left)),
      lt_of_le_of_ne (ht c) (fun e => h 0 (e ▸ (s.obj 0).right)), hc, h⟩
  obtain ⟨F, hF, hFφ⟩ := P.exists_diagram_of_innerMap hz hzk hkt ht sq.lift
    (fun d s c hc h => (hφB d s (hmemB s c hc h)).trans (hg₁ d s _ c hc h))
    (fun d e hze het s u => (hφB d _ (Or.inr ⟨e, hze, het, Chains.comp_mem_through s u⟩)).trans
      ((hg₂ d _ _ e hze het (Chains.comp_mem_through s u)).trans
        (HornDiagram.throughApp_comp P _ _ _ e hze het s u)))
  have hFT : ∀ (a b : J) (d : SimplexCategoryᵒᵖ) (s : (Chains a b).obj d),
      (G.map _ _).app d (F.app a b d s) = T.app a b d s := fun a b d s => by
    rcases eq_or_ne b t with hb | hb
    swap
    · rw [hF a b d s t hkt.ne' (Chains.mem_avoid_of_lt (lt_of_le_of_ne (ht b) hb) s), hPT]
    subst hb
    rcases eq_or_lt_of_le (hz a) with rfl | ha
    · rw [hFφ]
      exact congrArg (fun ψ : Chains z t ⟶ _ => ψ.app d s) sq.fac_right
    · rw [hF a t d s z hzk.ne (Chains.mem_avoid_of_gt ha s), hPT]
  have hFk : ∀ (a b : J) (ha : a ≠ k) (hb : b ≠ k) (d : SimplexCategoryᵒᵖ)
      (s : (Chains a b).obj d), s ∈ (Chains.avoid k a b).obj d →
        F.app a b d s = faceValue β ha hb d s := fun a b ha hb d s hs => by
    rcases eq_or_ne b t with hb' | hb'
    swap
    · have h := Chains.mem_avoid_of_lt (lt_of_le_of_ne (ht b) hb') s
      rw [hF a b d s t hkt.ne' h, faceValue_eq_app β ha hb s t hkt.ne' h hs]
    subst hb'
    rcases eq_or_lt_of_le (hz a) with rfl | ha'
    · rw [hFφ, hφk d s hs]
    · have h := Chains.mem_avoid_of_gt ha' s
      rw [hF a t d s z hzk.ne h, faceValue_eq_app β ha hb s z hzk.ne h hs]
  refine ⟨SSet.yonedaEquiv.symm (F.toFunctor : (SimplicialNerve C) _⦋n + 2⦌), ?_, ?_⟩
  · refine boundary.hom_ext fun c => ?_
    by_cases hc : c = 1
    · subst hc
      rw [boundary.ι_ι_assoc]
      apply SSet.yonedaEquiv.injective
      refine ((congrArg SSet.yonedaEquiv (SSet.yonedaEquiv_symm_naturality_left
        (X := SimplicialNerve C) _ _)).trans (Equiv.apply_symm_apply _ _)).trans ?_
      refine enrichedFunctor_ext_of_sigma fun i j d s => ?_
      have hne : ∀ l, faceMap n 1 l ≠ k := faceMap_ne n 1
      refine (congrArg (fun p => (⟨_, _, p⟩ : Σ X Y : C, (sHom X Y).obj d))
        (hFk _ _ (hne i.as) (hne j.as) d (Chains.push (faceMap n 1) s)
          (Chains.push_mem_avoid _ k hne s))).trans ((mk_sCast _ _ _).trans ?_)
      refine (congrArg (chainValue (midFace β) d) ?_ :
        chainValue (midFace β) d ⟨_, _, Chains.push (midRetraction n) (Chains.push (faceMap n 1) s)⟩
          = chainValue (midFace β) d ⟨i.as, j.as, s⟩)
      refine Chains.sigma_mk_eq s _ (midRetraction_faceMap _) (midRetraction_faceMap _)
        fun l => ?_
      rw [Chains.push_obj, Chains.push_obj, Set.image_image]
      exact (Set.image_congr fun x _ => midRetraction_faceMap x).trans (Set.image_id _)
    · have h := ι_comp_yonedaEquiv_symm_toFunctor 1 (hornOfBoundary β) P
        (HornDiagram.isFace_ofHorn _) F hF
      have h' := congrArg (horn.ι 1 c hc ≫ ·) h
      exact h'
  · refine (yonedaEquiv_symm_comp _ _).trans (SSet.yonedaEquiv.symm_apply_eq.2 ?_)
    refine enrichedFunctor_ext_of_sigma fun i j d s => ?_
    exact (congrArg (fun p => (⟨G.obj (hornObj (hornOfBoundary β) i.as),
      G.obj (hornObj (hornOfBoundary β) j.as), p⟩ : Σ X Y : D, (sHom X Y).obj d))
        (hFT i.as j.as d s)).trans (mk_sCast _ _ _)

omit β τ

/-- A boundary of dimension one over an edge of the coherent nerves fills, when the maps of
mapping objects are trivial fibrations. -/
theorem exists_edge_fill (hG : ∀ X Y : C, (monomorphisms SSet.{v}).rlp (G.map X Y))
    (β : (∂Δ[1] : SSet.{max u v}) ⟶ SimplicialNerve C)
    (τ : (Δ[1] : SSet.{max u v}) ⟶ SimplicialNerve D)
    (hτ : β ≫ mapOfEnriched G = ∂Δ[1].ι ≫ τ) :
    ∃ σ : Δ[1] ⟶ SimplicialNerve C, ∂Δ[1].ι ≫ σ = β ∧ σ ≫ mapOfEnriched G = τ := by
  let S : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 2))) D :=
    SSet.yonedaEquiv τ
  let x : Fin 2 → C := fun i =>
    EnrichedFunctor.obj (β.app (op ⦋0⦌) (InfinityCat.boundaryVertex 0 i)) ⟨ULift.up 0⟩
  have hx : ∀ i, G.obj (x i) = S.obj ⟨ULift.up i⟩ := fun i =>
    congrArg (fun T : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 1))) D =>
      T.obj ⟨ULift.up 0⟩) ((congrArg (fun φ : (∂Δ[1] : SSet.{max u v}) ⟶ SimplicialNerve D =>
        φ.app (op ⦋0⦌) (InfinityCat.boundaryVertex 0 i)) hτ).trans
          (app_objEquiv_symm τ (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)))
  let f : S.obj ⟨ULift.up 0⟩ ⟶ S.obj ⟨ULift.up 1⟩ := (underlying S).map
    (edgePath (⟨0⟩ : ULift.{v} (Fin 2)) ⟨1⟩ (Fin.zero_le (1 : Fin 2)))
  let f₀ : G.obj (x 0) ⟶ G.obj (x 1) := eqToHom (hx 0) ≫ f ≫ eqToHom (hx 1).symm
  have := hG (x 0) (x 1) (⊥ : (Δ[0] : SSet.{v}).Subcomplex).ι (monomorphisms.infer_property _)
  have sq : CommSq (Subcomplex.isInitialBot.to _) (⊥ : (Δ[0] : SSet.{v}).Subcomplex).ι
      (G.map (x 0) (x 1)) (SSet.yonedaEquiv.symm (homEquiv' _ _ f₀)) :=
    ⟨Subcomplex.isInitialBot.hom_ext _ _⟩
  let f' : x 0 ⟶ x 1 := (homEquiv' _ _).symm (SSet.yonedaEquiv sq.lift)
  have hf' : (underlying G).map f' = f₀ := by
    rw [underlying_map]
    apply (homEquiv' _ _).symm_apply_eq.2
    rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_comp, sq.fac_right, Equiv.apply_symm_apply]
  have hvert : ∀ T : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 1))) C,
      T = (ofNerve C).app (op ⦋0⦌) (nerveEquiv.symm (T.obj ⟨ULift.up 0⟩)) := eq_ofNerve_zero
  refine ⟨SSet.yonedaEquiv.symm ((ofNerve C).app _ (ComposableArrows.mk₁ f')),
    boundary.hom_ext fun i => ?_, (yonedaEquiv_symm_comp _ _).trans
      (SSet.yonedaEquiv.symm_apply_eq.2 ?_)⟩
  · rw [boundary.ι_ι_assoc]
    apply SSet.yonedaEquiv.injective
    refine ((congrArg SSet.yonedaEquiv (SSet.yonedaEquiv_symm_naturality_left
      (X := SimplicialNerve C) _ _)).trans (Equiv.apply_symm_apply _ _)).trans ?_
    rw [SSet.yonedaEquiv_comp]
    refine ((SSet.δ_naturality_apply (ofNerve C) i (ComposableArrows.mk₁ f')).symm).trans ?_
    refine Eq.trans ?_ (hvert _).symm
    refine congrArg ((ofNerve C).app _) ?_
    have hv : ∀ i : Fin 2, InfinityCat.boundaryVertex.{max u v} 0 i.rev =
        (boundary.ι.{max u v} i).app (op ⦋0⦌) (SSet.yonedaEquiv (𝟙 Δ[0])) := fun i => by
      refine Subtype.ext ?_
      apply stdSimplex.objEquiv.injective
      ext l
      fin_cases i <;> fin_cases l <;> rfl
    have hi : ∀ i : Fin 2,
        (ComposableArrows.mk₁ f').obj ((SimplexCategory.δ i).toOrderHom 0) = x i.rev := fun i => by
      fin_cases i <;> rfl
    exact ComposableArrows.ext₀ ((hi i).trans (congrArg (fun v => EnrichedFunctor.obj
      (β.app (op ⦋0⦌) v) ⟨ULift.up 0⟩) (hv i)))
  · refine (ConcreteCategory.congr_hom (NatTrans.congr_app (ofNerve_comp_mapOfEnriched G) (op ⦋1⦌))
      (ComposableArrows.mk₁ f')).trans ?_
    refine Eq.trans ?_ (eq_ofOrderFunctor_mk₁ S).symm
    refine congrArg ((ofNerve D).app _) ?_
    refine ComposableArrows.ext₁ (hx 0) (hx 1) ?_
    exact hf'

/-- A simplicial functor that is surjective on objects and whose maps of mapping objects are
trivial fibrations gives a trivial fibration of coherent nerves. -/
theorem rlp_monomorphisms_mapOfEnriched (hobj : Function.Surjective G.obj)
    (hG : ∀ X Y : C, (monomorphisms SSet.{v}).rlp (G.map X Y)) :
    (monomorphisms SSet.{max u v}).rlp (mapOfEnriched G) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨m⟩
  refine ⟨fun {β τ} sq => ?_⟩
  suffices ∃ σ : Δ[m] ⟶ SimplicialNerve C, ∂Δ[m].ι ≫ σ = β ∧ σ ≫ mapOfEnriched G = τ by
    obtain ⟨σ, h₁, h₂⟩ := this
    exact ⟨⟨{ l := σ, fac_left := h₁, fac_right := h₂ }⟩⟩
  match m, β, τ, sq with
  | 0, β, τ, _ =>
    obtain ⟨X, hX⟩ := hobj (EnrichedFunctor.obj (SSet.yonedaEquiv τ) ⟨ULift.up 0⟩)
    refine ⟨SSet.yonedaEquiv.symm ((ofNerve C).app _ (nerveEquiv.symm X)), boundary.hom_ext₀,
      (yonedaEquiv_symm_comp _ _).trans (SSet.yonedaEquiv.symm_apply_eq.2 ?_)⟩
    refine Eq.trans ?_ (eq_ofNerve_zero (SSet.yonedaEquiv τ)).symm
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (ofNerve_comp_mapOfEnriched G) (op ⦋0⦌))
      (nerveEquiv.symm X)).trans (congrArg ((ofNerve D).app _) ?_)
    exact ComposableArrows.ext₀ hX
  | 1, β, τ, sq => exact exists_edge_fill G hG β τ sq.w
  | n + 2, β, τ, sq => exact exists_boundary_fill G β τ hG sq.w

end CoherentNerve
