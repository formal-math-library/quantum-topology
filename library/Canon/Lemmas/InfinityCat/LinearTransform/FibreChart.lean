import Canon.Lemmas.InfinityCat.LinearTransform.ModuleMap
import Canon.Lemmas.InfinityCat.LinearTransform.Spans

/-!
# The fibres of a tensored infinity-category as products

Let `f : A ⟶ B` lie over `N(Δᵒᵖ)`, `s` be a vertex of the base and `v` an edge out of the family
over `s` with the marked vertex added.  An object of the chart is a family of `A` over `s` with a
span of coCartesian edges in `B` out of one family, over the marked edge to the image of the
family of `A` and over `v`.  The chart is trivially fibred over the fibre at `s` of `B`, as
tensored over `A`, and, when the spans are trivially fibred over their ends, over the product of
the fibre of `A` at `s` and the fibre of `B` at the end of `v`.  A monoidal functor out of `B`
maps the charts compatibly with both projections.

## Main results

* `InfinityCat.moduleChart`, with `moduleChart.toFibre` and `moduleChart.toLast`.
* `InfinityCat.moduleChart.rlp_toFibre`, `InfinityCat.moduleChart.rlp_toProd`.
* `InfinityCat.moduleChart.exists_map`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite

namespace InfinityCat

variable {A B E : SSet.{u}} (p : A ⟶ NDelta.{u} 1) (q : B ⟶ NDelta.{u} 1) (f : A ⟶ B)
  (s : (NDelta.{u} 1) _⦋0⦌) (v : Δ[0] ⟶ (ihom (Δ[1] : SSet.{u})).obj (NDelta.{u} 1))

/-- The marked edge at a vertex of the base, as a family over the point. -/
noncomputable abbrev NDelta.markedEdgeAt :
    Δ[0] ⟶ (ihom (Δ[1] : SSet.{u})).obj (NDelta.{u} 1) :=
  SSet.yonedaEquiv.symm s ≫ NDelta.markedArrow

/-- A family of `A` over `s` with a span over the marked edge and `v` whose first end is its
image. -/
noncomputable abbrev moduleChart : SSet.{u} :=
  pullback ((fibre p s).ι ≫ f) (edgeSpans.left q (NDelta.markedEdgeAt s) v ≫ arrowEnd B 1)

namespace moduleChart

/-- The first edges of the spans of the chart are objects of `B`, as tensored over itself. -/
theorem range_left_le :
    Subcomplex.range ((pullback.snd _ _ : moduleChart p q f s v ⟶ _) ≫
      edgeSpans.left q (NDelta.markedEdgeAt s) v) ≤ selfTensored q := by
  refine selfTensored.range_le _ ?_ fun y => ?_
  · have e : ((pullback.snd _ _ : moduleChart p q f s v ⟶ _) ≫
        edgeSpans.left q (NDelta.markedEdgeAt s) v) ≫ arrowEnd B 1 ≫ q =
          pullback.snd _ _ ≫ edgeSpans.base q (NDelta.markedEdgeAt s) v ≫
            SSet.yonedaEquiv.symm s := by
      rw [Category.assoc, ← map_arrowEnd, edgeSpans.left_map_assoc]
      simp only [Category.assoc, NDelta.markedArrow_arrowEnd_one, Category.comp_id]
    rw [Category.assoc, edgeSpans.left_map, e]
    simp only [Category.assoc]
  · exact edgeSpans.isCoCartesianEdge_left q (NDelta.markedEdgeAt s) v _

/-- The object of `B`, as tensored over `A`, of an object of the chart. -/
noncomputable def toModule : moduleChart p q f s v ⟶ leftModuleOfFunctor q f :=
  pullback.lift (pullback.fst _ _ ≫ (fibre p s).ι) (Subcomplex.lift _ (range_left_le p q f s v))
    (by
      change _ = Subcomplex.lift _ _ ≫ (selfTensored q).ι ≫ arrowEnd B 1
      rw [← Category.assoc (Subcomplex.lift _ _), Subcomplex.lift_ι, Category.assoc, Category.assoc]
      exact pullback.condition)

/-- The object of `A` of the object of `B`, as tensored over `A`. -/
theorem toModule_toAlgebra : toModule p q f s v ≫ leftModuleOfFunctor.toAlgebra q f =
    pullback.fst _ _ ≫ (fibre p s).ι :=
  pullback.lift_fst _ _ _

/-- The edge of the object of `B`, as tensored over `A`, is the first edge of the span. -/
theorem toModule_arrow : toModule p q f s v ≫ leftModuleOfFunctor.arrow q f =
    pullback.snd _ _ ≫ edgeSpans.left q (NDelta.markedEdgeAt s) v := by
  rw [toModule, leftModuleOfFunctor.arrow, pullback.lift_snd_assoc, Subcomplex.lift_ι]

/-- The chart maps into the fibre at `s` of `B`, as tensored over `A`. -/
noncomputable def toFibre : moduleChart p q f s v ⟶
    (fibre (leftModuleOfFunctor.toAlgebra q f ≫ p) s : SSet.{u}) :=
  Subcomplex.lift (toModule p q f s v) (range_le_fibre _ _ _ (by
    rw [← Category.assoc, toModule_toAlgebra, Category.assoc, fibre_ι_comp, comp_const]))

/-- The object of the fibre is the object of the tensored infinity-category. -/
theorem toFibre_ι : toFibre p q f s v ≫ (fibre _ s).ι = toModule p q f s v :=
  Subcomplex.lift_ι _ _

variable {c : (NDelta.{u} 1) _⦋0⦌} (hc : v ≫ arrowEnd _ 1 = SSet.const c)

/-- The second end of the span of an object of the chart. -/
noncomputable def toLast : moduleChart p q f s v ⟶ (fibre q c : SSet.{u}) :=
  Subcomplex.lift
    (pullback.snd _ _ ≫ edgeSpans.right q (NDelta.markedEdgeAt s) v ≫ arrowEnd B 1)
    (range_le_fibre _ _ _ (by
      simp only [Category.assoc, ← map_arrowEnd]
      rw [edgeSpans.right_map_assoc, hc, comp_const, comp_const]))

/-- The second end, as an object of `B`. -/
theorem toLast_ι : toLast p q f s v hc ≫ (fibre q c).ι =
    pullback.snd _ _ ≫ edgeSpans.right q (NDelta.markedEdgeAt s) v ≫ arrowEnd B 1 :=
  Subcomplex.lift_ι _ _

variable {p q f s v}

/-- **The chart is trivially fibred over the fibre** of `B`, as tensored over `A`. -/
theorem rlp_toFibre (hq : IsCoCartesianFibration q) (hf : f ≫ q = p)
    (hv : NDelta.markedEdgeAt s ≫ arrowEnd _ 0 = v ≫ arrowEnd _ 0) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp (toFibre p q f s v) := by
  intro K' K i hi
  have : Mono i := hi
  refine ⟨fun {a b} sq => ?_⟩
  let m := b ≫ (fibre (leftModuleOfFunctor.toAlgebra q f ≫ p) s).ι
  let l := m ≫ leftModuleOfFunctor.arrow q f
  let τ : K ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
  have hms : (m ≫ leftModuleOfFunctor.toAlgebra q f) ≫ p = SSet.const s := by
    rw [Category.assoc, Category.assoc, fibre_ι_comp, comp_const]
  have hlq : l ≫ (ihom (Δ[1] : SSet.{u})).map q = τ ≫ NDelta.markedEdgeAt s := by
    simp only [l, leftModuleOfFunctor.arrow, Category.assoc, selfTensored.ι_map]
    simp only [← Category.assoc]
    refine congrArg (· ≫ NDelta.markedArrow) ?_
    rw [Category.assoc, selfTensored.toBase, ← Category.assoc (pullback.snd f _),
      ← pullback.condition]
    simp only [Category.assoc, hf]
    simp only [m, leftModuleOfFunctor.toAlgebra, Category.assoc] at hms ⊢
    rw [hms, SSet.yonedaEquiv_symm_zero, comp_const]
  have hla : i ≫ l = (a ≫ pullback.snd _ _) ≫ edgeSpans.left q (NDelta.markedEdgeAt s) v := by
    rw [Category.assoc, ← toModule_arrow, ← toFibre_ι, Category.assoc, reassoc_of% sq.w]
    rfl
  obtain ⟨r, hr, hrq, hr₀, hrc⟩ := hq.exists_edges i (τ ≫ v) (l ≫ arrowEnd B 0)
    (a ≫ pullback.snd _ _ ≫ edgeSpans.right q (NDelta.markedEdgeAt s) v)
    (by rw [Category.assoc, ← map_arrowEnd, reassoc_of% hlq, Category.assoc]
        rw [← Category.assoc (SSet.yonedaEquiv.symm s), hv])
    (by simp only [Category.assoc]; rw [edgeSpans.right_map]
        simp only [← Category.assoc]
        exact congrArg (· ≫ v) (stdSimplex.isTerminalObj₀.hom_ext _ _))
    (by simp only [Category.assoc]; rw [← edgeSpans.left_start, reassoc_of% hla])
    (fun x => edgeSpans.isCoCartesianEdge_right q _ v _)
  obtain ⟨σ, hσl, hσr, -⟩ := edgeSpans.exists_lift q (NDelta.markedEdgeAt s) v τ l r hlq hrq
    hr₀.symm (fun x => selfTensored.isCoCartesianEdge_vertex
      ((pullback.snd f (selfTensored.toOperad q)).app _ (m.app _ x))) hrc
  let aA : K ⟶ (fibre p s : SSet.{u}) :=
    Subcomplex.lift (m ≫ leftModuleOfFunctor.toAlgebra q f) (range_le_fibre _ _ _ hms)
  have haA : aA ≫ (fibre p s).ι = m ≫ leftModuleOfFunctor.toAlgebra q f := Subcomplex.lift_ι _ _
  refine ⟨⟨⟨pullback.lift aA σ ?_, ?_, ?_⟩⟩⟩
  · rw [reassoc_of% haA, reassoc_of% hσl]
    simp only [l, leftModuleOfFunctor.toAlgebra, leftModuleOfFunctor.arrow, Category.assoc]
    exact congrArg (m ≫ ·) pullback.condition
  · refine pullback.hom_ext ?_ (edgeSpans.hom_ext q _ v ?_ ?_ ?_)
    · rw [← cancel_mono (fibre p s).ι, Category.assoc, Category.assoc, pullback.lift_fst_assoc,
        haA, Category.assoc a, ← toModule_toAlgebra, ← toFibre_ι]
      simp only [Category.assoc]
      rw [reassoc_of% sq.w]
      rfl
    · simp only [Category.assoc, pullback.lift_snd_assoc]
      rw [hσl, hla, Category.assoc]
    · simp only [Category.assoc, pullback.lift_snd_assoc]
      rw [hσr, hr]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · rw [← cancel_mono (fibre _ s).ι, Category.assoc, toFibre_ι]
    refine pullback.hom_ext ?_ ?_
    · change (_ ≫ toModule p q f s v) ≫ leftModuleOfFunctor.toAlgebra q f =
        m ≫ leftModuleOfFunctor.toAlgebra q f
      rw [Category.assoc, toModule_toAlgebra, pullback.lift_fst_assoc, haA]
    · rw [← cancel_mono (selfTensored q).ι, Category.assoc, Category.assoc]
      refine (congrArg (pullback.lift aA σ _ ≫ ·) (toModule_arrow p q f s v)).trans ?_
      rw [pullback.lift_snd_assoc, hσl]
      simp only [l, m, leftModuleOfFunctor.arrow, Category.assoc]

/-- **The chart is trivially fibred over the product** when the spans are trivially fibred over
their ends. -/
theorem rlp_toProd (hf : f ≫ q = p)
    (hsp : (MorphismProperty.monomorphisms SSet.{u}).rlp
      (edgeSpans.toEnds q (NDelta.markedEdgeAt s) v)) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      (lift (pullback.fst _ _) (toLast p q f s v hc) :
        moduleChart p q f s v ⟶ (fibre p s : SSet.{u}) ⊗ (fibre q c : SSet.{u})) := by
  intro K' K i hi
  have : Mono i := hi
  refine ⟨fun {a b} sq => ?_⟩
  let τ : K ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
  have hfst : i ≫ b ≫ fst _ _ = a ≫ pullback.fst _ _ := by
    rw [← reassoc_of% sq.w, lift_fst]
  have hsnd : i ≫ b ≫ snd _ _ = a ≫ toLast p q f s v hc := by
    rw [← reassoc_of% sq.w, lift_snd]
  let e : K ⟶ spanEnds q (NDelta.markedEdgeAt s) v := pullback.lift
    (lift (b ≫ fst _ _ ≫ (fibre p s).ι ≫ f) (b ≫ snd _ _ ≫ (fibre q c).ι)) τ (by
      rw [lift_map, comp_lift]
      simp only [Category.assoc, hf, fibre_ι_comp, comp_const, hc,
        NDelta.markedArrow_arrowEnd_one, Category.comp_id, SSet.yonedaEquiv_symm_zero])
  obtain ⟨σ, hσ, hσe⟩ := exists_lift_of_rlp_mono hsp i (a ≫ pullback.snd _ _) e (by
    refine pullback.hom_ext (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
      (stdSimplex.isTerminalObj₀.hom_ext _ _)
    · simp only [e, Category.assoc, edgeSpans.toEnds_left, pullback.lift_fst_assoc, lift_fst]
      rw [reassoc_of% hfst, ← pullback.condition]
    · simp only [e, Category.assoc, edgeSpans.toEnds_right, pullback.lift_fst_assoc, lift_snd]
      rw [reassoc_of% hsnd, toLast_ι])
  refine ⟨⟨⟨pullback.lift (b ≫ fst _ _) σ ?_, ?_, ?_⟩⟩⟩
  · rw [← edgeSpans.toEnds_left, reassoc_of% hσe]
    simp only [e, pullback.lift_fst_assoc, lift_fst, Category.assoc]
  · refine pullback.hom_ext ?_ ?_
    · rw [Category.assoc, pullback.lift_fst, hfst]
    · rw [Category.assoc, pullback.lift_snd, hσ]
  · refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, lift_fst]
      exact pullback.lift_fst _ _ _
    · rw [← cancel_mono (fibre q c).ι]
      simp only [Category.assoc, lift_snd_assoc]
      rw [toLast_ι,
        pullback.lift_snd_assoc, ← edgeSpans.toEnds_right, reassoc_of% hσe]
      simp only [e, pullback.lift_fst_assoc, lift_snd]

variable {qE : E ⟶ NDelta.{u} 1} {h : B ⟶ E}

/-- **A monoidal functor maps the charts**, compatibly with the projections. -/
theorem exists_map (hh : IsMonoidalFunctor q qE h)
    (φ : leftModuleOfFunctor q f ⟶ leftModuleOfFunctor qE (f ≫ h))
    (hφ : φ ≫ leftModuleOfFunctor.toAlgebra qE (f ≫ h) = leftModuleOfFunctor.toAlgebra q f)
    (hφa : φ ≫ leftModuleOfFunctor.arrow qE (f ≫ h) =
      leftModuleOfFunctor.arrow q f ≫ (ihom (Δ[1] : SSet.{u})).map h) :
    ∃ Ψ : moduleChart p q f s v ⟶ moduleChart p qE (f ≫ h) s v,
      Ψ ≫ pullback.fst _ _ = pullback.fst _ _ ∧
      Ψ ≫ toModule p qE (f ≫ h) s v = toModule p q f s v ≫ φ ∧
      Ψ ≫ pullback.snd _ _ ≫ edgeSpans.right qE (NDelta.markedEdgeAt s) v =
        pullback.snd _ _ ≫ edgeSpans.right q (NDelta.markedEdgeAt s) v ≫
          (ihom (Δ[1] : SSet.{u})).map h ∧
      Ψ ≫ toLast p qE (f ≫ h) s v hc = toLast p q f s v hc ≫ fibreMap h hh.1 c := by
  let u₀ := NDelta.markedEdgeAt s
  obtain ⟨σ, hσl, hσr, -⟩ := edgeSpans.exists_lift qE u₀ v
    (pullback.snd _ _ ≫ edgeSpans.base q u₀ v : moduleChart p q f s v ⟶ Δ[0])
    (pullback.snd _ _ ≫ edgeSpans.left q u₀ v ≫ (ihom (Δ[1] : SSet.{u})).map h)
    (pullback.snd _ _ ≫ edgeSpans.right q u₀ v ≫ (ihom (Δ[1] : SSet.{u})).map h)
    (by simp only [Category.assoc, ← Functor.map_comp, hh.1, edgeSpans.left_map])
    (by simp only [Category.assoc, ← Functor.map_comp, hh.1, edgeSpans.right_map])
    (by simp only [Category.assoc, map_arrowEnd]; rw [edgeSpans.left_start_assoc])
    (fun x => by
      simp only [NatTrans.comp_app_apply]
      rw [ihomEdge_ihomMap]
      exact hh.2 _ (edgeSpans.isCoCartesianEdge_left q u₀ v _))
    (fun x => by
      simp only [NatTrans.comp_app_apply]
      rw [ihomEdge_ihomMap]
      exact hh.2 _ (edgeSpans.isCoCartesianEdge_right q u₀ v _))
  let Ψ : moduleChart p q f s v ⟶ moduleChart p qE (f ≫ h) s v :=
    pullback.lift (pullback.fst _ _) σ (by
      rw [reassoc_of% hσl, map_arrowEnd]
      simpa only [Category.assoc] using
        congrArg (· ≫ h) (pullback.condition (f := (fibre p s).ι ≫ f)
          (g := edgeSpans.left q u₀ v ≫ arrowEnd B 1)))
  refine ⟨Ψ, pullback.lift_fst _ _ _, ?_, ?_, ?_⟩
  · refine pullback.hom_ext ?_ ?_
    · change (Ψ ≫ _) ≫ leftModuleOfFunctor.toAlgebra qE (f ≫ h) =
        (_ ≫ φ) ≫ leftModuleOfFunctor.toAlgebra qE (f ≫ h)
      rw [Category.assoc, toModule_toAlgebra, pullback.lift_fst_assoc, Category.assoc, hφ,
        toModule_toAlgebra]
    · rw [← cancel_mono (selfTensored qE).ι]
      simp only [Category.assoc]
      change Ψ ≫ toModule p qE (f ≫ h) s v ≫ leftModuleOfFunctor.arrow qE (f ≫ h) =
        toModule p q f s v ≫ φ ≫ leftModuleOfFunctor.arrow qE (f ≫ h)
      rw [toModule_arrow, pullback.lift_snd_assoc, hσl, hφa, ← Category.assoc (toModule p q f s v),
        toModule_arrow, Category.assoc]
  · rw [pullback.lift_snd_assoc, hσr]
  · rw [← cancel_mono (fibre qE c).ι, Category.assoc, toLast_ι, pullback.lift_snd_assoc,
      reassoc_of% hσr, map_arrowEnd, Category.assoc,
      show fibreMap h hh.1 c ≫ (fibre qE c).ι = (fibre q c).ι ≫ h from Subcomplex.lift_ι _ _,
      ← Category.assoc (toLast p q f s v hc), toLast_ι]
    simp only [u₀, Category.assoc]

end moduleChart

end InfinityCat
