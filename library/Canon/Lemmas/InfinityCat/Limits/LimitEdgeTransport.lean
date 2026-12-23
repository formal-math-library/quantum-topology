import Canon.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.CoCartesianFunctorEdge
import Canon.Lemmas.InfinityCat.CoCartesianInvertible
import Canon.Lemmas.InfinityCat.Limits.RelativeLimitEdge
import Canon.Lemmas.InfinityCat.PointwiseInvertible

/-!
# Edges of limit cones whose associated functor keeps the limit

Let `q` be a coCartesian fibration over a quasicategory, and let an edge of cones over diagrams
join two limit cones in fibres, with coCartesian members in the diagrams.  If a functor
associated to the edge of the base carries the first limit cone to a limit cone, then the apex
of the edge is coCartesian: the cone carried by the functor gives a coCartesian edge out of the
first cone, and two paths of diagrams with coCartesian members and one start differ by an
invertible edge (compare Lurie, *Higher topos theory*, Proposition 5.1.2.2).

## Main results

* `InfinityCat.relativeDiagrams.exists_comparisonTriangle`
* `InfinityCat.relativeLimitCones.isCoCartesianEdge_apex_of_associatedFunctor`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {X S L : SSet.{u}} [Quasicategory S] {q : X ⟶ S}

open MonoidalClosed (curry uncurry)

/-- **Two paths of coCartesian diagrams with one start and one base edge** are joined by a
triangle with invertible third side. -/
theorem relativeDiagrams.exists_comparisonTriangle (hq : InnerFibration q)
    (w w' : Δ[1] ⟶ relativeDiagrams q L) (hb : base w = base w')
    (hs : SSet.stdSimplex.δ 1 ≫ w = SSet.stdSimplex.δ 1 ≫ w')
    (hw : ∀ l : L _⦋0⦌, IsCoCartesianEdge q
      (SSet.yonedaEquiv (lift (const l) (𝟙 _) ≫ diagram w)))
    (hw' : ∀ l : L _⦋0⦌, IsCoCartesianEdge q
      (SSet.yonedaEquiv (lift (const l) (𝟙 _) ≫ diagram w'))) :
    ∃ t : (relativeDiagrams q L) _⦋2⦌, (relativeDiagrams q L).δ 2 t = SSet.yonedaEquiv w ∧
      (relativeDiagrams q L).δ 1 t = SSet.yonedaEquiv w' ∧
      Nonempty (Edge.mk' ((relativeDiagrams q L).δ 0 t)).InvStruct := by
  have := hq
  have P := horn₂₀.isPushout.{u}.map (tensorLeft L)
  let σ₀ : L ⊗ (Λ[2, 0] : SSet.{u}) ⟶ X := P.desc (diagram w) (diagram w') (by
    change L ◁ SSet.stdSimplex.δ 1 ≫ diagram w = L ◁ SSet.stdSimplex.δ 1 ≫ diagram w'
    rw [← diagram_natural, ← diagram_natural, hs])
  let v : Δ[2] ⟶ S := SSet.stdSimplex.σ 1 ≫ base w
  have h₁ : L ◁ horn₂₀.ι₀₁ ≫ σ₀ = diagram w := P.inl_desc _ _ _
  have h₂ : L ◁ horn₂₀.ι₀₂ ≫ σ₀ = diagram w' := P.inr_desc _ _ _
  obtain ⟨σ, hσ₀, hσq⟩ := exists_lift_horn_zero_family hq σ₀ (snd _ _ ≫ v) (P.hom_ext
    (by
      change L ◁ horn₂₀.ι₀₁ ≫ σ₀ ≫ q = L ◁ horn₂₀.ι₀₁ ≫ L ◁ Λ[2, 0].ι ≫ snd _ _ ≫ v
      rw [reassoc_of% h₁, diagram_comp, whiskerLeft_snd_assoc, whiskerLeft_snd_assoc,
        horn.ι_ι_assoc]
      exact congrArg (snd _ _ ≫ ·) (SSet.stdSimplex.δ_comp_σ_succ_assoc (i := (1 : Fin 2)) _).symm)
    (by
      change L ◁ horn₂₀.ι₀₂ ≫ σ₀ ≫ q = L ◁ horn₂₀.ι₀₂ ≫ L ◁ Λ[2, 0].ι ≫ snd _ _ ≫ v
      rw [reassoc_of% h₂, diagram_comp, whiskerLeft_snd_assoc, whiskerLeft_snd_assoc,
        horn.ι_ι_assoc]
      exact congrArg (snd _ _ ≫ ·) ((SSet.stdSimplex.δ_comp_σ_self_assoc (i := (1 : Fin 2)) _).trans
        hb).symm))
    (fun l => by
      convert hw l using 1
      rw [← h₁]
      exact congrArg (σ₀.app _) (Prod.ext
        (congrArg (fun ψ : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => L.map ψ.op l)
          (Subsingleton.elim _ _))
        (Subtype.ext (SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl))))
  obtain ⟨d, hd, hdb⟩ := exists_hom (p := q) (L := L) σ v hσq
  have hd₂ : SSet.stdSimplex.δ 2 ≫ d = w := by
    refine hom_ext ?_ ?_
    · rw [diagram_natural, hd, ← h₁, ← hσ₀, ← whiskerLeft_comp_assoc, horn.ι_ι]
    · rw [relativeDiagrams.base, Category.assoc]
      exact (congrArg (SSet.stdSimplex.δ 2 ≫ ·) hdb).trans
        (SSet.stdSimplex.δ_comp_σ_succ_assoc (i := (1 : Fin 2)) _)
  have hd₁ : SSet.stdSimplex.δ 1 ≫ d = w' := by
    refine hom_ext ?_ ?_
    · rw [diagram_natural, hd, ← h₂, ← hσ₀, ← whiskerLeft_comp_assoc, horn.ι_ι]
    · rw [relativeDiagrams.base, Category.assoc]
      exact ((congrArg (SSet.stdSimplex.δ 1 ≫ ·) hdb).trans
        (SSet.stdSimplex.δ_comp_σ_self_assoc (i := (1 : Fin 2)) _)).trans hb
  let s : S _⦋0⦌ := (base w).app _ (stdSimplex.obj₀Equiv.symm 1)
  have hv : SSet.stdSimplex.δ 0 ≫ v = (const s : Δ[1] ⟶ S) := by
    have e : (SSet.stdSimplex.δ (0 : Fin 3) ≫ SSet.stdSimplex.σ (1 : Fin 2) :
        (Δ[1] : SSet.{u}) ⟶ Δ[1]) = const (stdSimplex.obj₀Equiv.symm 1) :=
      SSet.yonedaEquiv.injective (SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)
    rw [← Category.assoc, e, const_comp]
  have hμ : (L ◁ SSet.stdSimplex.δ 0 ≫ σ) ≫ q = const s := by
    rw [Category.assoc, hσq, whiskerLeft_snd_assoc, hv, comp_const]
  let μ : L ⊗ Δ[1] ⟶ (fibre q s : SSet.{u}) := Subcomplex.lift _ (range_le_fibre q s _ hμ)
  have hinv : ((ihom L).obj (fibre q s : SSet.{u})).IsInvertibleEdge
      (SSet.yonedaEquiv (curry μ)) := by
    refine isInvertibleEdge_curry_of_components μ fun l => ?_
    let tl : X _⦋2⦌ := SSet.yonedaEquiv (lift (const l) (𝟙 _) ≫ σ)
    have hδ : ∀ i : Fin 3, X.δ i tl =
        SSet.yonedaEquiv (lift (const l) (𝟙 _) ≫ L ◁ SSet.stdSimplex.δ i ≫ σ) := fun i => by
      rw [← yonedaEquiv_δ_comp, ← Category.assoc, ← Category.assoc]
      refine congrArg SSet.yonedaEquiv (congrArg (· ≫ σ) ?_)
      ext m a <;> rfl
    have h0 : IsCoCartesianEdge q (X.δ 0 tl) := by
      refine IsCoCartesianEdge.second_of_triangle hq tl ?_ ?_
      · rw [hδ, ← hd, ← diagram_natural, hd₂]
        exact hw l
      · rw [hδ, ← hd, ← diagram_natural, hd₁]
        exact hw' l
    let e : (fibre q s : SSet.{u}) _⦋1⦌ := SSet.yonedaEquiv (lift (const l) (𝟙 _) ≫ μ)
    obtain ⟨I⟩ := IsCoCartesianEdge.invStruct_fibre (Edge.mk' e) (by
      convert h0 using 1
      rw [hδ]
      rfl)
    exact ⟨I⟩
  refine ⟨SSet.yonedaEquiv d, ?_, ?_, ?_⟩
  · rw [← yonedaEquiv_δ_comp, hd₂]
  · rw [← yonedaEquiv_δ_comp, hd₁]
  · obtain ⟨Ψ, hΨd, hΨb⟩ := exists_hom (p := q) (L := L)
      ((ihom.ev L).app (fibre q s : SSet.{u}) ≫ (fibre q s).ι) (const s)
      (by rw [Category.assoc, fibre_ι_comp, comp_const, comp_const])
    obtain ⟨I⟩ := hinv
    refine ⟨(I.map Ψ).ofEq ?_⟩
    change Ψ.app _ (SSet.yonedaEquiv (curry μ)) = (relativeDiagrams q L).δ 0 (SSet.yonedaEquiv d)
    rw [← SSet.yonedaEquiv_comp, ← yonedaEquiv_δ_comp]
    refine congrArg SSet.yonedaEquiv (hom_ext ?_ ?_)
    · rw [diagram_natural, diagram_natural, hd, hΨd, ← Category.assoc,
        ← MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_curry, Subcomplex.lift_ι]
    · rw [relativeDiagrams.base, relativeDiagrams.base, Category.assoc, Category.assoc]
      refine (congrArg (curry μ ≫ ·) hΨb).trans ?_
      refine (comp_const _ _).trans ?_
      exact (hv.symm.trans (congrArg (SSet.stdSimplex.δ 0 ≫ ·) hdb.symm))

namespace relativeLimitCones

/-- **The apex of an edge of limit cones is coCartesian** when a functor associated to the edge
of the base keeps the first of the limits. -/
theorem isCoCartesianEdge_apex_of_associatedFunctor (hq : IsCoCartesianFibration q)
    {s t : S _⦋0⦌} (f : Edge s t) {F : (fibre q s : SSet.{u}) ⟶ (fibre q t : SSet.{u})}
    (hFa : IsAssociatedFunctor q f F) (c' : Δ[1] ⟶ relativeLimitCones q L)
    (hbase : apex c' ≫ q = SSet.yonedaEquiv.symm f.edge)
    (h₁ : IsLimitInFibre (c'.app _ (stdSimplex.obj₀Equiv.symm 1)))
    (hd : ∀ l : L _⦋0⦌, IsCoCartesianEdge q
      (SSet.yonedaEquiv (lift (const l) (𝟙 _) ≫ relativeDiagrams.diagram (c' ≫ toDiagrams q L))))
    (k₀ : L ⊗ Δ[1] ⟶ (fibre q s : SSet.{u})) (x₀ : (fibre q s : SSet.{u}) _⦋0⦌)
    (hk : k₀ ≫ (fibre q s).ι = coneAt (c'.app _ (stdSimplex.obj₀Equiv.symm 0)))
    (hx : x₀.1 = apexAt (c'.app _ (stdSimplex.obj₀Equiv.symm 0)))
    (hF : IsFinalCone (k₀ ≫ F) (F.app _ x₀)) :
    IsCoCartesianEdge q (SSet.yonedaEquiv (apex c')) := by
  have := hq.1
  obtain ⟨Φ, ⟨hΦq, hΦe⟩, hΦ₀, hΦ₁⟩ := hFa
  have hk₀ : ι₀ ≫ k₀ = const x₀ := by
    rw [← cancel_mono (fibre q s).ι, Category.assoc, hk, coneAt_app, ι₀_comp_assoc, ι₀_cone,
      lift_snd_assoc, const_comp, const_comp]
    exact congrArg const hx.symm
  -- the cones carried by the transformation
  obtain ⟨c, hcone, hapex⟩ := exists_hom (p := q) (L := L) (T := Δ[1])
    (lift (lift (fst _ _ ≫ fst L Δ[1]) (snd _ _) ≫ k₀) (fst _ _ ≫ snd L Δ[1]) ≫ Φ)
    (lift (const x₀) (𝟙 _) ≫ Φ)
    (by
      ext m ⟨l, r⟩
      exact congrArg (fun w => Φ.app m (w, r))
        (congrArg (fun φ : L ⟶ (fibre q s : SSet.{u}) => φ.app m l) hk₀))
    (by
      simp only [Category.assoc, hΦq, lift_snd_assoc, Category.id_comp])
  let e := SSet.yonedaEquiv c
  let e' := SSet.yonedaEquiv c'
  have hv : ∀ (a : Δ[1] ⟶ relativeLimitCones q L) (i : Fin 2),
      (relativeLimitCones q L).δ i.rev (SSet.yonedaEquiv a) =
        a.app _ (stdSimplex.obj₀Equiv.symm i) := fun a i => by
    fin_cases i
    · exact (yonedaEquiv_symm_app_zero _).symm.trans (by rw [Equiv.symm_apply_apply]; rfl)
    · exact (yonedaEquiv_symm_app_one _).symm.trans (by rw [Equiv.symm_apply_apply]; rfl)
  have hc₀ : c.app _ (stdSimplex.obj₀Equiv.symm 0) =
      c'.app _ (stdSimplex.obj₀Equiv.symm 0) := by
    refine vertex_ext ?_ ?_
    · rw [coneAt_app, hcone, ← hk]
      ext m y
      exact congrArg (fun φ : (fibre q s : SSet.{u}) ⟶ X => φ.app m (k₀.app m y)) hΦ₀
    · rw [← hx]
      refine (congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ X =>
        φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) hapex).trans ?_
      refine (congrArg (fun w => Φ.app (op ⦋0⦌) (w, stdSimplex.obj₀Equiv.symm 0))
        (const_app_vertex (X := (Δ[1] : SSet.{u})) x₀ (stdSimplex.obj₀Equiv.symm 0))).trans ?_
      exact congrArg (fun φ : (fibre q s : SSet.{u}) ⟶ X => φ.app (op ⦋0⦌) x₀) hΦ₀
  have hcl : IsLimitInFibre (c.app _ (stdSimplex.obj₀Equiv.symm 1)) := by
    intro t' h x hh hxa
    have hxa' : x.1 = (F.app _ x₀).1 := by
      refine hxa.trans ((congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ X =>
        φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) hapex).trans ?_)
      refine (congrArg (fun w => Φ.app (op ⦋0⦌) (w, stdSimplex.obj₀Equiv.symm 1))
        (const_app_vertex (X := (Δ[1] : SSet.{u})) x₀ (stdSimplex.obj₀Equiv.symm 1))).trans ?_
      exact congrArg (fun φ : (fibre q s : SSet.{u}) ⟶ X => φ.app (op ⦋0⦌) x₀) hΦ₁
    obtain rfl : t' = t := by
      rw [← (vertex_mem_fibre_iff q t' x.1).1 x.2, hxa']
      exact (vertex_mem_fibre_iff q t (F.app _ x₀).1).1 (F.app _ x₀).2
    obtain rfl : x = F.app _ x₀ := Subtype.ext hxa'
    obtain rfl : h = k₀ ≫ F := by
      rw [← cancel_mono (fibre q t').ι, Category.assoc, ← hΦ₁, hh, coneAt_app, hcone]
      ext m y
      rfl
    exact hF
  have hcq : apex c ≫ q = SSet.yonedaEquiv.symm f.edge := by
    rw [hapex, Category.assoc, hΦq, lift_snd_assoc, Category.id_comp]
  obtain ⟨tr, htr₂, htr₁, htr₀⟩ := relativeDiagrams.exists_comparisonTriangle hq.1
    (c ≫ toDiagrams q L) (c' ≫ toDiagrams q L)
    (by rw [base_comp_toDiagrams, base_comp_toDiagrams, hcq, hbase])
    (by
      rw [← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ toDiagrams q L) (SSet.yonedaEquiv.injective ?_)
      rw [yonedaEquiv_δ_comp, yonedaEquiv_δ_comp]
      exact ((hv c 0).trans hc₀).trans (hv c' 0).symm)
    (fun l => by
      convert hΦe ((ι₁ ≫ k₀).app _ l) using 2
      rw [diagram_comp_toDiagrams, hcone]
      ext m r
      exact congrArg (fun w => Φ.app m (w, r))
        (NatTrans.naturality_apply (ι₁ ≫ k₀)
          (SimplexCategory.const m.unop ⦋0⦌ 0).op l))
    hd
  have key := isCoCartesianEdge_apex hq e e'
    (((hv c' 0).trans hc₀.symm).trans (hv c 0).symm)
    (isFinalOver_toDiagrams hq _ ((congrArg IsLimitInFibre (hv c 1)).mpr hcl))
    (isFinalOver_toDiagrams hq _ ((congrArg IsLimitInFibre (hv c' 1)).mpr h₁))
    (by
      rw [← SSet.yonedaEquiv_comp]
      change IsCoCartesianEdge q (SSet.yonedaEquiv (apex c))
      rw [hapex]
      exact hΦe x₀)
    tr (htr₂.trans (SSet.yonedaEquiv_comp _ _)) (htr₁.trans (SSet.yonedaEquiv_comp _ _)) htr₀
  rwa [← SSet.yonedaEquiv_comp] at key

end relativeLimitCones

end InfinityCat
