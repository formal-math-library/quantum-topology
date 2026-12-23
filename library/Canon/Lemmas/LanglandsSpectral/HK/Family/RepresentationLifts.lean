import Canon.Lemmas.LanglandsSpectral.HK.Family.RepresentationTriples

/-!
# Lifts along operations that keep the output to the spaces of representations

The space over an operation on which representations live depends only on the output, so a family
of arrows of operations that keep the output lifts to these spaces from its end, relative to a
part where it is constant and over constant algebras.

## Main results

* `LanglandsSpectral.exists_representation_lift`.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet
  SSet.ArrowRetraction

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {C : SSet.{u + 1}}

/-- An edge of operations with the simplex of a relabelling arrow relabels. -/
theorem isRelabelling_homEquiv {a b : FactorisationOperation.{u + 1}} (f : a ⟶ b)
    (hf : IsRelabelling f) {x y : (nerve.{0, u + 1} FactorisationOperation.{u + 1}) _⦋0⦌}
    (E : SSet.Edge x y) (hE : E.edge = ComposableArrows.mk₁ f) :
    IsRelabelling (nerve.homEquiv E) := by
  obtain rfl : x = nerveEquiv.symm a := by
    rw [← E.src_eq, hE]
    exact ComposableArrows.ext₀ rfl
  obtain rfl : y = nerveEquiv.symm b := by
    rw [← E.tgt_eq, hE]
    exact ComposableArrows.ext₀ rfl
  obtain rfl : E = nerve.edgeMk f := SSet.Edge.ext hE
  rw [nerve.homEquiv_edgeMk]
  exact hf

/-- The morphism of tuples of a degenerate edge is an identification. -/
theorem tupleMorphism_fst_eq (γ : C ⟶ (operationTuples X).left) (c : C _⦋0⦌) :
    ∃ e, tupleMorphism (vertexEdge c) (fst C Δ[1] ≫ γ) = eqToHom e := by
  have aux : ∀ {x y : (nerve.{u, u + 1} (operationTupleFunctor X).Elements) _⦋0⦌}
      (E : SSet.Edge x y) (z : (nerve.{u, u + 1} (operationTupleFunctor X).Elements) _⦋0⦌),
      E.edge = (SSet.Edge.id z).edge → ∃ e, nerve.homEquiv E = eqToHom e := by
    intro x y E z hE
    obtain rfl : x = z := E.src_eq.symm.trans ((congrArg _ hE).trans (SSet.Edge.id z).src_eq)
    obtain rfl : y = x := E.tgt_eq.symm.trans ((congrArg _ hE).trans (SSet.Edge.id x).tgt_eq)
    obtain rfl : E = SSet.Edge.id y := SSet.Edge.ext hE
    exact ⟨rfl, nerve.homEquiv_id _⟩
  exact aux _ ((γ ≫ tupleChains X).app _ c) (σ_naturality_apply (γ ≫ tupleChains X) 0 c)

/-- Along the lift of a family of arrows that keep the output each tuple relabels to its end. -/
theorem exists_isTupleRelabelling (θ : C ⟶ nerve (Arrow FactorisationOperation.{u + 1}))
    (hθ : ∀ c, KeepsOutput (arrowAt θ c).hom) {γ : C ⟶ (operationTuples X).left}
    {τ : C ⊗ Δ[1] ⟶ (operationTuples X).left} (hτ₁ : ι₁ ≫ τ = γ)
    (hτ : τ ≫ (operationTuples X).hom = lift (nerveArrowCylinder θ)
      (fst _ _ ≫ γ ≫ (operationTuples X).hom ≫ snd _ _)) (v : (C ⊗ Δ[1] : SSet.{u + 1}) _⦋0⦌) :
    ∃ φ : nerveEquiv ((τ ≫ tupleChains X).app _ v) ⟶
      nerveEquiv (((fst C Δ[1] ≫ γ) ≫ tupleChains X).app _ v), IsTupleRelabelling φ := by
  have hend : nerveEquiv ((τ ≫ tupleChains X).app _ ((ι₁ : C ⟶ C ⊗ Δ[1]).app _ v.1)) =
      nerveEquiv (((fst C Δ[1] ≫ γ) ≫ tupleChains X).app _ v) :=
    congrArg (fun f : C ⟶ _ => nerveEquiv ((f ≫ tupleChains X).app _ v.1)) hτ₁
  obtain hv | hv := prod_stdSimplex_one_vertex v
  swap
  · have e : nerveEquiv ((τ ≫ tupleChains X).app _ v) =
        nerveEquiv (((fst C Δ[1] ≫ γ) ≫ tupleChains X).app _ v) :=
      (congrArg (fun w => nerveEquiv ((τ ≫ tupleChains X).app _ w)) hv).trans hend
    exact ⟨eqToHom e, .of_eqToHom e⟩
  have e : nerveEquiv ((τ ≫ tupleChains X).app _ v) =
      nerveEquiv ((τ ≫ tupleChains X).app _ ((ι₀ ≫ 𝟙 (C ⊗ Δ[1])).app _ v.1)) :=
    congrArg (fun w => nerveEquiv ((τ ≫ tupleChains X).app _ w)) hv
  refine ⟨eqToHom e ≫ tupleMorphism (vertexEdge v.1) τ ≫ eqToHom hend,
    (IsTupleRelabelling.of_eqToHom e).comp (IsTupleRelabelling.comp ⟨?_, ?_⟩
      (IsTupleRelabelling.of_eqToHom hend))⟩
  · have hop : (τ ≫ tupleChains X) ≫ tupleOperations X = nerveArrowCylinder θ := by
      rw [Category.assoc, tupleChains_operations, ← Category.assoc, hτ, lift_fst]
    have hc := homEquiv_map_congr (vertexEdge v.1) hop
    have h₁ : nerve.homEquiv ((vertexEdge v.1).map ((τ ≫ tupleChains X) ≫ tupleOperations X)) =
        (tupleMorphism (vertexEdge v.1) τ).1.1 :=
      homEquiv_map_operationNerveMap (CategoryOfElements.π (operationTupleFunctor X) ⋙
        CategoryTheory.Prod.fst FactorisationOperation.{u + 1} (CommAlgCat.{u} k))
        ((vertexEdge v.1).map (τ ≫ tupleChains X))
    have h₂ := isRelabelling_homEquiv (arrowAt θ v.1).hom (hθ v.1).isRelabelling
      ((vertexEdge v.1).map (nerveArrowCylinder θ)) (arrowCylinder_component θ v.1)
    rw [h₁] at hc
    have aux : ∀ {a a' b b' : FactorisationOperation.{u + 1}} (g : a ⟶ b) (h : a' ⟶ b')
        (p : b = b') (q : a = a'), g ≫ eqToHom p = eqToHom q ≫ h → IsRelabelling h →
        IsRelabelling g := by
      rintro a _ b _ g h rfl rfl hg hh
      rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp] at hg
      rwa [hg]
    exact aux _ _ _ _ hc h₂
  · obtain ⟨e₀, e₁, he⟩ := tupleMorphism_snd (β := τ) (β' := fst C Δ[1] ≫ γ) (by
      rw [← Category.assoc, hτ, lift_snd, Category.assoc]) v.1
    obtain ⟨e', he'⟩ := tupleMorphism_fst_eq γ v.1
    obtain ⟨e'', he''⟩ := (IsTupleRelabelling.of_eqToHom e').algebra
    rw [he', he'', eqToHom_trans, comp_eqToHom_iff, eqToHom_trans] at he
    exact ⟨_, he⟩

/-- A homotopy of tuples over a constant one is constant. -/
theorem tuple_homotopy_const {A : SSet.{u + 1}} {H : A ⊗ Δ[1] ⟶ (operationTuples X).left}
    {γ : A ⟶ (operationTuples X).left}
    (h : H ≫ (operationTuples X).hom = fst _ _ ≫ γ ≫ (operationTuples X).hom)
    (h₁ : ι₁ ≫ H = γ) : H = fst _ _ ≫ γ := by
  have e := (isDiscreteLeftFibration_operationTuples X).eq_fst_comp_of_homotopy H h
  have e₁ : ι₁ ≫ H = ι₀ ≫ H := by
    conv_lhs => rw [e]
    rw [ι₁_fst_assoc]
  rw [e, ← e₁, h₁]

/-- A simplex of a cylinder over the end `1` is the end of its first component. -/
theorem eq_ι₁_of_mem {d : SimplexCategoryᵒᵖ} (x : (C ⊗ Δ[1] : SSet.{u + 1}).obj d)
    (h : x.2 ∈ (Subcomplex.ofSimplex (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) :
      (Δ[1] : SSet.{u + 1}).Subcomplex).obj d) :
    x = (ι₁ : C ⟶ C ⊗ Δ[1]).app d x.1 := by
  obtain ⟨f, hf⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 h
  refine Prod.ext rfl (hf.symm.trans ?_)
  exact congrArg (fun g : d.unop ⟶ ⦋0⦌ => (Δ[1] : SSet.{u + 1}).map g.op
    (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (SimplexCategory.isTerminalZero.hom_ext _ _)

/-- **Representations lift along operations that keep the output**, from the end of a family of
arrows, relative to a part where it is constant and over constant algebras. -/
theorem exists_representation_lift (W : Prestack k)
    (θ : C ⟶ nerve (Arrow FactorisationOperation.{u + 1}))
    (hθ : ∀ c, KeepsOutput (arrowAt θ c).hom) (A : C.Subcomplex)
    (w : C ⟶ (representationPoints X W).left)
    (hw : w ≫ representationPoints.toOperation X W = θ ≫ nerveMap Arrow.rightFunc)
    (hA : A.ι ▷ Δ[1] ≫ nerveArrowCylinder θ =
      fst _ _ ≫ A.ι ≫ w ≫ representationPoints.toOperation X W) :
    ∃ l : C ⊗ Δ[1] ⟶ (representationPoints X W).left,
      ι₁ ≫ l = w ∧ A.ι ▷ Δ[1] ≫ l = fst _ _ ≫ A.ι ≫ w ∧
      l ≫ representationPoints.toOperation X W = nerveArrowCylinder θ ∧
      l ≫ representationPoints.toAlgebras X W =
        fst _ _ ≫ w ≫ representationPoints.toAlgebras X W := by
  let γ : C ⟶ (operationTuples X).left := w ≫ (representationPoints X W).hom
  have hγ : γ ≫ (operationTuples X).hom ≫ fst _ _ = θ ≫ nerveMap Arrow.rightFunc :=
    (Category.assoc _ _ _).trans hw
  obtain ⟨τ, hτ₁, hτ⟩ := exists_tuple_lift θ hθ γ hγ
  have hτA : A.ι ▷ Δ[1] ≫ τ = fst _ _ ≫ A.ι ≫ γ := by
    refine tuple_homotopy_const ?_ (by rw [ι₁_comp_assoc, hτ₁])
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, hτ, lift_fst]
      exact hA.trans (congrArg (fst _ _ ≫ A.ι ≫ ·) (Category.assoc _ _ _).symm)
    · simp only [Category.assoc, hτ, lift_snd, whiskerRight_fst_assoc]
  let K' : (C ⊗ Δ[1]).Subcomplex :=
    A.unionProd (Subcomplex.ofSimplex (stdSimplex.obj₀Equiv.symm (1 : Fin 2)))
  have hK' : K'.ι ≫ τ = (K'.ι ≫ fst _ _) ≫ γ := by
    ext d ⟨x, hx⟩
    rcases (Subcomplex.mem_unionProd_iff _ _ _).1 hx with h | h
    · refine (congrArg (fun z => τ.app d z) (eq_ι₁_of_mem x h)).trans ?_
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hτ₁ d) x.1
    · exact ConcreteCategory.congr_hom (NatTrans.congr_app hτA d)
        ((⟨x.1, h⟩, x.2) : ((A : SSet.{u + 1}) ⊗ Δ[1]).obj d)
  -- the relabelled triples and the homotopy
  obtain ⟨G, hG₁, hG₂, hG₃⟩ := exists_transfer τ γ (fst C Δ[1])
    (by rw [← Category.assoc τ, hτ, lift_snd]) (exists_isTupleRelabelling θ hθ hτ₁ hτ)
  obtain ⟨R, hR₁, hR₂, hR₃⟩ := exists_transfer γ γ (𝟙 C) (Category.id_comp _) fun v =>
    ⟨eqToHom (by rw [Category.id_comp]), .of_eqToHom _⟩
  rw [Category.comp_id] at hR₁
  rw [Category.id_comp] at hR₂
  obtain ⟨Φ, hΦ₀, hΦ₁, hΦ⟩ := exists_transfer_homotopy γ R hR₁ hR₂ hR₃
  let N := (operationIncidence X).hom
  let j : Triples (K'.ι ≫ τ) ⟶ Triples τ := arrowTriplesMap K'.ι rfl N
  let π : Triples (K'.ι ≫ τ) ⟶ Triples γ := arrowTriplesMap (K'.ι ≫ fst _ _) hK'.symm N
  have hjG : j ≫ G = π ≫ R := by
    have hp : (j ≫ G) ≫ triplePoint γ N = (π ≫ R) ≫ triplePoint γ N := by
      simp only [Category.assoc]
      rw [hG₁, hR₁, ← Category.assoc, arrowTriplesMap_point, arrowTriplesMap_point, Category.assoc]
    refine triples_hom_ext hp (tupleArrow_ext ?_ ?_) ?_
    · rw [Category.assoc, Category.assoc (π ≫ R), ← triplePoint_comp, ← Category.assoc (j ≫ G),
        hp, Category.assoc]
    · rw [Category.assoc, toHomotopy_comp, Category.assoc π, toHomotopy_comp π, Category.assoc,
        Category.assoc, hG₂, hR₂]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc (j ▷ Δ[1]), Category.assoc (π ▷ Δ[1]), lift_fst, lift_fst,
          whiskerRight_fst_assoc,
          whiskerRight_fst_assoc]
        have e : j ≫ triplePoint τ N ≫ fst C Δ[1] ≫ γ = π ≫ triplePoint γ N ≫ γ :=
          (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (arrowTriplesMap_point _ _ _)).trans
            ((Category.assoc _ _ _).trans (((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans
              ((Category.assoc _ _ _).symm.trans
                (congrArg (· ≫ γ) (arrowTriplesMap_point _ _ _).symm))).trans
                (Category.assoc _ _ _))))
        rw [← Category.assoc j, e, Category.assoc π]
      · simp only [Category.assoc, lift_snd, tripleAlgebras]
        rw [← Category.assoc (j ▷ Δ[1]), ← toHomotopy_comp, ← Category.assoc (π ▷ Δ[1]),
          ← toHomotopy_comp, arrowTriplesMap_arrow, arrowTriplesMap_arrow]
    · rw [Category.assoc, hG₃, Category.assoc, hR₃]
      exact ((Category.assoc j _ _).symm.trans
        (congrArg (· ≫ incidencePoints X) (arrowTriplesMap_end _ _ _))).trans
        ((Category.assoc π _ _).symm.trans
          (congrArg (· ≫ incidencePoints X) (arrowTriplesMap_end _ _ _))).symm
  -- maps to the prestack
  let Tγ : Over (operationTuples X).left := Over.mk γ
  let f₁ : Triples γ ⟶ _ :=
    mappingFibration.adjunctMap (T := Tγ) (N := operationIncidence X)
      (W := (Over.pullback (operationTuples.toAlgebras X)).obj W.obj) (Over.homMk w rfl)
  let F : Triples γ ⟶ W.points := f₁ ≫ pullback.fst _ _
  have hf₁ : f₁ ≫ pullback.snd W.obj.hom (operationTuples.toAlgebras X) =
      tripleEnd γ N ≫ N :=
    mappingFibration.adjunctMap_hom (T := Tγ) _
  have hF : F ≫ W.proj = tripleEnd γ N ≫ N ≫ operationTuples.toAlgebras X := by
    rw [Category.assoc, pullback.condition, reassoc_of% hf₁]
  have hGalg : G ≫ tripleEnd γ N ≫ N ≫ operationTuples.toAlgebras X =
      tripleEnd τ N ≫ N ≫ operationTuples.toAlgebras X := by
    rw [← Category.assoc (tripleEnd γ N), tripleEnd_hom, ← Category.assoc (tripleEnd τ N),
      tripleEnd_hom]
    simp only [operationTuples.toAlgebras, Category.assoc]
    rw [← ι₁_comp_assoc, ← Category.assoc (G ▷ Δ[1]), ← toHomotopy_comp, reassoc_of% hG₂,
      lift_snd]
  have hjalg : j ≫ tripleEnd τ N ≫ N = tripleEnd (K'.ι ≫ τ) N ≫ N := by
    rw [← Category.assoc, arrowTriplesMap_end]
  have hπalg : π ≫ tripleEnd γ N ≫ N = tripleEnd (K'.ι ≫ τ) N ≫ N := by
    rw [← Category.assoc, arrowTriplesMap_end]
  have : Mono j := mono_arrowTriplesMap K'.ι rfl N
  obtain ⟨L, hLq, hLj, hL₀⟩ := SSet.leftFibrations.exists_homotopy_lift W.property j
    (fst _ _ ≫ tripleEnd τ N ≫ N ≫ operationTuples.toAlgebras X) (π ▷ Δ[1] ≫ Φ ≫ F) (G ≫ F)
    (by
      rw [Category.assoc, Category.assoc]
      refine (congrArg (fun z => π ▷ Δ[1] ≫ Φ ≫ z) hF).trans ?_
      refine (congrArg (π ▷ Δ[1] ≫ ·) hΦ).trans ?_
      rw [whiskerRight_fst_assoc, whiskerRight_fst_assoc, reassoc_of% hπalg, reassoc_of% hjalg]
    )
    (by
      rw [ι₀_fst_assoc, Category.assoc]
      exact (congrArg (G ≫ ·) hF).trans hGalg)
    (by rw [← Category.assoc, hjG, ι₀_comp_assoc, reassoc_of% hΦ₀, Category.assoc])
  have hLe : j ≫ ι₁ ≫ L = π ≫ F := by
    rw [← ι₁_comp_assoc, hLj, ι₁_comp_assoc, reassoc_of% hΦ₁]
  let Tτ : Over (operationTuples X).left := Over.mk τ
  let g : (arrowsOut (operationIncidence X)).obj Tτ ⟶
      (Over.pullback (operationTuples.toAlgebras X)).obj W.obj :=
    Over.homMk (pullback.lift (ι₁ ≫ L) (tripleEnd τ N ≫ N) (by
      refine (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) hLq).trans ?_)
      rw [ι₁_fst_assoc, Category.assoc]))
      (pullback.lift_snd _ _ _)
  let lo := mappingFibration.ofAdjunct g
  let k₁ : Over.mk (K'.ι ≫ τ) ⟶ Tτ := Over.homMk K'.ι rfl
  let k₂ : Over.mk (K'.ι ≫ τ) ⟶ Tγ := Over.homMk (K'.ι ≫ fst _ _) hK'.symm
  have hl : k₁ ≫ lo = k₂ ≫ Over.homMk (U := Tγ)
      (V := mappingFibration (operationIncidence X)
        ((Over.pullback (operationTuples.toAlgebras X)).obj W.obj)) w rfl := by
    refine mappingFibration.hom_ext_adjunctMap ?_
    rw [mappingFibration.adjunctMap_comp, mappingFibration.adjunctMap_comp,
      mappingFibration.adjunctMap_ofAdjunct]
    change j ≫ pullback.lift (ι₁ ≫ L) (tripleEnd τ N ≫ N) _ = π ≫ f₁
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, hLe, Category.assoc]
    · rw [Category.assoc, pullback.lift_snd, hjalg, Category.assoc, hf₁, hπalg]
  have hl' : K'.ι ≫ lo.left = (K'.ι ≫ fst _ _) ≫ w := congrArg CommaMorphism.left hl
  have hlτ : lo.left ≫ (representationPoints X W).hom = τ := Over.w lo
  refine ⟨lo.left, ?_, ?_, ?_, ?_⟩
  · let i : C ⟶ (K' : SSet.{u + 1}) := Subcomplex.lift ι₁ (by
      rintro d _ ⟨x, rfl⟩
      exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
        ((Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨_, rfl⟩)))
    have hi : i ≫ K'.ι = ι₁ := Subcomplex.lift_ι _ _
    exact (congrArg (· ≫ lo.left) hi.symm).trans ((Category.assoc _ _ _).trans
      ((congrArg (i ≫ ·) hl').trans ((Category.assoc i _ w).symm.trans ((congrArg (· ≫ w)
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fst C Δ[1]) hi).trans (ι₁_fst C)))).trans
          (Category.id_comp w)))))
  · let i : (A : SSet.{u + 1}) ⊗ Δ[1] ⟶ (K' : SSet.{u + 1}) := Subcomplex.lift (A.ι ▷ Δ[1]) (by
      rintro d _ ⟨x, rfl⟩
      exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr x.1.2))
    have hi : i ≫ K'.ι = A.ι ▷ Δ[1] := Subcomplex.lift_ι _ _
    exact (congrArg (· ≫ lo.left) hi.symm).trans ((Category.assoc _ _ _).trans
      ((congrArg (i ≫ ·) hl').trans ((Category.assoc i _ w).symm.trans ((congrArg (· ≫ w)
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ fst C Δ[1]) hi).trans
          (whiskerRight_fst _ _)))).trans (Category.assoc _ _ _)))))
  · change lo.left ≫ (representationPoints X W).hom ≫ _ = _
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hlτ).trans ?_)
    rw [← Category.assoc, hτ, lift_fst]
  · change lo.left ≫ (representationPoints X W).hom ≫ _ ≫ _ = _
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hlτ).trans ?_)
    rw [← Category.assoc, hτ, lift_snd]
    simp only [γ, Category.assoc]
    rfl

end LanglandsSpectral
