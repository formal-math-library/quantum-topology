import Canon.Lemmas.LanglandsTheory.RepresentationObject.FieldValues
import Canon.Lemmas.LanglandsTheory.RepresentationObject.TripleEdges
import Canon.Lemmas.InfinityCat.UniqueLiftsFromStart
import Canon.LanglandsStatement.SatakeFunctor.RepresentationPoints

/-!
# Maps on a neighbourhood to an affine de Rham prestack are determined at the marked points

Let `σ` be a tuple over an animated algebra.  Two maps from its neighbourhood to `Y_dR`, `Y`
affine, with the same values at the points of the tuple are equal: an incidence over any arrow
out of `σ` with two different values keeps them different at a field, and there its point is the
point of one of the labels.

## Main results

* `LanglandsTheory.MarkedDetermined.eq_of_markedValues`: the maps are equal.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement
open LanglandsTheory.IncidenceEdges LanglandsTheory.FieldValues LanglandsTheory.TripleEdges

noncomputable section

namespace LanglandsTheory.MarkedDetermined

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- A chain of two objects with a given start is its arrow. -/
theorem eq_mk₁_of_start {C : Type*} [Category* C] (c : ComposableArrows C 1) {x : C}
    (h : c.obj 0 = x) : c = ComposableArrows.mk₁ (eqToHom h.symm ≫ c.map' 0 1) := by
  subst h
  exact ComposableArrows.ext₁ rfl rfl
    (((Category.id_comp _).trans (Category.comp_id _)).trans (Category.id_comp _)).symm

/-- A chain of two objects with a given end is its arrow. -/
theorem eq_mk₁_of_end {C : Type*} [Category* C] (c : ComposableArrows C 1) {y : C}
    (h : c.obj 1 = y) : c = ComposableArrows.mk₁ (c.map' 0 1 ≫ eqToHom h) := by
  subst h
  exact ComposableArrows.ext₁ rfl rfl
    (((Category.id_comp _).trans (Category.comp_id _)).trans (Category.comp_id _)).symm

/-- The reduced ring of a chain with one algebra. -/
theorem reducedChains_ring
    (γ : ((nerve FactorisationOperation.{u + 1} ⊗ animatedAlgebras k : SSet.{u + 1})) _⦋0⦌) :
    (((reducedChains (k := k)).app _ γ : ComposableArrows (OperationWithAlgebra k) 0).obj 0).2 =
      reducedRing γ.2 :=
  rfl

/-- The ring of a vertex of the tuples is the reduced ring of components of its algebra. -/
theorem tupleElement_ring (s : (operationTuples X).left _⦋0⦌) :
    (tupleElement s).1.2 = reducedRing ((operationTuples.toAlgebras X).app _ s) := by
  refine Eq.trans ?_ (reducedChains_ring ((operationTuples X).hom.app _ s))
  exact congrArg (fun c : ComposableArrows (OperationWithAlgebra k) 0 => (c.obj 0).2)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := reducedChains (k := k))
      (g := nerveMap (CategoryOfElements.π (operationTupleFunctor X)))) (op ⦋0⦌)) s).symm

/-- A pair over the element of a vertex is the pair of an incidence over it. -/
theorem exists_incidence (s : (operationTuples X).left _⦋0⦌)
    (q : (operationIncidenceProperty X).FullSubcategory)
    (h : (incidenceTuple X).obj q = tupleElement s) :
    ∃ z : (operationIncidence X).left _⦋0⦌,
      (operationIncidence X).hom.app _ z = s ∧ incidenceElement z = q := by
  let γ := (pullback.fst (reducedChains (k := k))
    (nerveMap (CategoryOfElements.π (operationTupleFunctor X)))).app _ s
  let d : (nerve (operationIncidenceProperty X).FullSubcategory) _⦋0⦌ := ComposableArrows.mk₀ q
  have w : SSet.yonedaEquiv.symm γ ≫ reducedChains =
      SSet.yonedaEquiv.symm d ≫ nerveMap ((operationIncidenceProperty X).ι ⋙
        CategoryOfElements.π (operationPairFunctor X)) := by
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := reducedChains (k := k))
      (g := nerveMap (CategoryOfElements.π (operationTupleFunctor X)))) _) s).trans ?_
    exact ComposableArrows.ext₀ (congrArg (fun e => e.1) h).symm
  let z := SSet.yonedaEquiv (pullback.lift _ _ w)
  have hz₁ : (pullback.fst (reducedChains (k := k)) (nerveMap ((operationIncidenceProperty X).ι ⋙
      CategoryOfElements.π (operationPairFunctor X)))).app _ z = γ := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, Equiv.apply_symm_apply]
  have hz₂ : (pullback.snd (reducedChains (k := k)) (nerveMap ((operationIncidenceProperty X).ι ⋙
      CategoryOfElements.π (operationPairFunctor X)))).app _ z = d := by
    rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]
  have hq : incidenceElement z = q :=
    congrArg (fun c : ComposableArrows (operationIncidenceProperty X).FullSubcategory 0 => c.obj 0)
      hz₂
  refine ⟨z, InfinityCat.elementsOver_ext _ ?_ (ComposableArrows.ext₀ ?_), hq⟩
  · have hf : (operationIncidence X).hom ≫ pullback.fst _ _ = pullback.fst _ _ :=
      pullback.lift_fst _ _ _
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hf _) z).trans hz₁
  · exact (tupleElement_hom z).trans ((congrArg (incidenceTuple X).obj hq).trans h)

/-- The chain of an edge of tuples from the tuple of an incidence is an arrow out of it. -/
theorem exists_tupleArrow (b : (operationTuples X).left _⦋1⦌)
    (z : (operationIncidence X).left _⦋0⦌)
    (hz : (operationIncidence X).hom.app _ z = (operationTuples X).left.δ 1 b) :
    ∃ (e₁ : (operationTupleFunctor X).Elements)
      (m : (incidenceTuple X).obj (incidenceElement z) ⟶ e₁),
      tupleChain b = ComposableArrows.mk₁ m ∧
        e₁ = tupleElement ((operationTuples X).left.δ 0 b) := by
  have h₀ : (tupleChain b).obj 0 = (incidenceTuple X).obj (incidenceElement z) :=
    (tupleElement_δ b 1).symm.trans ((congrArg tupleElement hz.symm).trans (tupleElement_hom z))
  exact ⟨_, eqToHom h₀.symm ≫ (tupleChain b).map' 0 1,
    eq_mk₁_of_start _ h₀, (tupleElement_δ b 0).symm⟩

/-- An incidence moves along an edge of tuples over a constant operation. -/
theorem exists_incidenceEdge_of_degenerate (b : (operationTuples X).left _⦋1⦌)
    (ρ : (nerve FactorisationOperation.{u + 1} : SSet.{u + 1}) _⦋0⦌)
    (hb : ((operationTuples X).hom ≫ fst _ _).app _ b = (nerve FactorisationOperation).σ 0 ρ)
    (z : (operationIncidence X).left _⦋0⦌)
    (hz : (operationIncidence X).hom.app _ z = (operationTuples X).left.δ 1 b) :
    ∃ e : (operationIncidence X).left _⦋1⦌, (operationIncidence X).hom.app _ e = b ∧
      (operationIncidence X).left.δ 1 e = z := by
  obtain ⟨e₁, m, hm, -⟩ := exists_tupleArrow b z hz
  have hop : ∃ h, m.1.1 = eqToHom h := by
    have h₁ : ComposableArrows.mk₁ m.1.1 =
        ((nerve FactorisationOperation.{u + 1} : SSet.{u + 1}).σ 0 ρ :
          ComposableArrows FactorisationOperation.{u + 1} 1) := by
      refine Eq.trans ?_ hb
      refine Eq.trans ?_ (congrArg (fun c : ComposableArrows (OperationWithAlgebra k) 1 =>
        c ⋙ CategoryTheory.Prod.fst _ _) (ConcreteCategory.congr_hom (NatTrans.congr_app
          (pullback.condition (f := reducedChains (k := k))
            (g := nerveMap (CategoryOfElements.π (operationTupleFunctor X)))) (op ⦋1⦌)) b)).symm
      refine Eq.trans ?_ (congrArg (fun c : ComposableArrows (operationTupleFunctor X).Elements 1 =>
        (c ⋙ CategoryOfElements.π _) ⋙ CategoryTheory.Prod.fst _ _) hm).symm
      exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    have h₂ := Functor.congr_hom h₁ (homOfLE (Fin.zero_le (1 : Fin 2)))
    refine ⟨(Functor.congr_obj h₁ 0).trans (Functor.congr_obj h₁ 1).symm, h₂.trans ?_⟩
    change eqToHom _ ≫ (ρ : ComposableArrows FactorisationOperation.{u + 1} 0).map (𝟙 _) ≫
      eqToHom _ = _
    erw [CategoryTheory.Functor.map_id, Category.id_comp, eqToHom_trans]
    rfl
  obtain ⟨h, hm₁⟩ := hop
  let w := incidenceElement z
  let ψ := (algSpec (CommRingCat.of k)).map m.1.2.op
  have hx : ∀ i, e₁.2.down.1 i =
      ψ ≫ w.obj.2.down.1.1 (FactorisationOperation.labelMap m.1.1 i) :=
    fun i => (congrFun (congrArg Subtype.val (congrArg ULift.down m.2)) i).symm
  have key : ∀ {ρ₀ ρ' : FactorisationOperation.{u + 1}} (h : ρ₀ = ρ'),
      ((FactorisationOperation.colour ρ₀).isHecke = true →
        (FactorisationOperation.colour ρ').isHecke = true) ∧
      ∀ j, ∃ i, FactorisationOperation.labelMap (eqToHom h) i = j := by
    rintro _ _ rfl
    exact ⟨id, fun j => ⟨j, FactorisationOperation.labelMap_id j⟩⟩
  have hp : operationIncidenceProperty X ⟨e₁.1, ⟨(e₁.2.down, ψ ≫ w.obj.2.down.2)⟩⟩ := by
    refine ⟨(key h).1 w.property.1, fun s => ?_⟩
    obtain ⟨j, hj⟩ := w.property.2.restrict ψ.left s
    obtain ⟨i, hi⟩ := (key h).2 j
    refine ⟨i, hj.trans ?_⟩
    change _ = _ ≫ 𝟙 _ ≫ (e₁.2.down.1 i).left
    rw [hx, hm₁]
    exact congrArg (fun l => _ ≫ 𝟙 _ ≫ (ψ ≫ w.obj.2.down.1.1 l).left) hi.symm
  obtain ⟨e, he, he', -⟩ := exists_incidenceEdge b z hz ⟨_, hp⟩
    (ObjectProperty.homMk (CategoryOfElements.homMk _ _ m.1
      (congrArg ULift.up (Prod.ext (congrArg ULift.down m.2) rfl))))
    (hm.trans (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans
      (Category.comp_id _)).symm))
  exact ⟨e, he, he'⟩

/-- An incidence over the end of an edge with a field as reduced ring is the end of the incidence
of one of the labels at the start. -/
theorem exists_markedEdge (b : (operationTuples X).left _⦋1⦌)
    (z' : (operationIncidence X).left _⦋0⦌)
    (hz' : (operationIncidence X).hom.app _ z' = (operationTuples X).left.δ 0 b)
    (hF : IsField (tupleElement ((operationTuples X).left.δ 0 b)).1.2) :
    ∃ e : (operationIncidence X).left _⦋1⦌, (operationIncidence X).hom.app _ e = b ∧
      (operationIncidence X).left.δ 0 e = z' ∧
      ∃ i, (incidenceElement ((operationIncidence X).left.δ 1 e)).obj.2.down.2 =
        (incidenceElement ((operationIncidence X).left.δ 1 e)).obj.2.down.1.1 i := by
  have ht : tupleElement ((operationTuples X).left.δ 0 b) =
      (incidenceTuple X).obj (incidenceElement z') :=
    (congrArg tupleElement hz'.symm).trans (tupleElement_hom z')
  let w' := incidenceElement z'
  rw [ht] at hF
  obtain ⟨j, hj⟩ := exists_eq_of_liesInGraphs hF _ _ w'.property.2
  let m : (tupleChain b).obj 0 ⟶ (incidenceTuple X).obj w' :=
    (tupleChain b).map' 0 1 ≫ eqToHom ((tupleElement_δ b 0).symm.trans ht)
  have hH : (FactorisationOperation.colour ((tupleChain b).obj 0).1.1).isHecke = true :=
    m.1.1.post.hecke_of_meets m.1.1.map_root w'.property.1
  let i := FactorisationOperation.labelMap m.1.1 j
  have hp : operationIncidenceProperty X
      ⟨((tupleChain b).obj 0).1, ⟨(((tupleChain b).obj 0).2.down,
        ((tupleChain b).obj 0).2.down.1 i)⟩⟩ :=
    ⟨hH, fun _ => ⟨i, by simp⟩⟩
  obtain ⟨z, hz, hzq⟩ := exists_incidence ((operationTuples X).left.δ 1 b) ⟨_, hp⟩
    (tupleElement_δ b 1).symm
  have hpt : (operationPairFunctor X).map m.1 (⟨(((tupleChain b).obj 0).2.down,
      ((tupleChain b).obj 0).2.down.1 i)⟩) = w'.obj.2 :=
    congrArg ULift.up (Prod.ext (congrArg ULift.down m.2)
      ((congrFun (congrArg Subtype.val (congrArg ULift.down m.2)) j).trans hj.symm))
  obtain ⟨f, hf⟩ : ∃ f : incidenceElement z ⟶ w', tupleChain b =
      ComposableArrows.mk₁ ((incidenceTuple X).map f) := by
    rw [hzq]
    exact ⟨ObjectProperty.homMk (CategoryOfElements.homMk _ _ m.1 hpt),
      (eq_mk₁_of_end (tupleChain b) ((tupleElement_δ b 0).symm.trans ht)).trans rfl⟩
  obtain ⟨e, he, he', he''⟩ := exists_incidenceEdge b z hz w' f hf
  refine ⟨e, he, incidence_ext ?_ he'', ?_⟩
  · rw [hz', ← he]
    exact (SSet.δ_naturality_apply _ _ _)
  · rw [he', hzq]
    exact ⟨i, rfl⟩

section Values

variable (A : CommAlgCat.{u} k)

/-- The target: points of an affine `Y_dR` over the algebras of the tuples. -/
abbrev affineTarget (X : Over (Spec (CommRingCat.of k))) : Over (operationTuples X).left :=
  (Over.pullback (operationTuples.toAlgebras X)).obj
    (schemeDeRham ((algSpec (CommRingCat.of k)).obj (op A))).obj

variable {A} {σ : (Δ[0] : SSet.{u + 1}) ⟶ (operationTuples X).left}
  (f f' : (arrowsOut (operationIncidence X)).obj (Over.mk σ) ⟶ affineTarget A X)

/-- The value of a map at a simplex of the triples. -/
abbrev value {n : SimplexCategory}
    (τ : SSet.stdSimplex.obj n ⟶ ((arrowsOut (operationIncidence X)).obj (Over.mk σ)).left) :=
  SSet.yonedaEquiv (τ ≫ f.left ≫ pullback.fst _ _)

/-- The algebra of a value is that of the end of its arrow. -/
theorem value_proj {n : SimplexCategory}
    (τ : SSet.stdSimplex.obj n ⟶ ((arrowsOut (operationIncidence X)).obj (Over.mk σ)).left) :
    (schemeDeRham ((algSpec (CommRingCat.of k)).obj (op A))).proj.app _ (value f τ) =
      (operationTuples.toAlgebras X).app _ (SSet.yonedaEquiv
        (τ ≫ ((arrowsOut (operationIncidence X)).obj (Over.mk σ)).hom)) := by
  rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp, Category.assoc, Category.assoc,
    Category.assoc]
  refine congrArg SSet.yonedaEquiv (congrArg (τ ≫ ·) ?_)
  rw [pullback.condition, ← Category.assoc]
  exact congrArg (· ≫ _) (Over.w f)

/-- A face of a value. -/
theorem δ_value {n : ℕ}
    (τ : SSet.stdSimplex.obj ⦋n + 1⦌ ⟶ ((arrowsOut (operationIncidence X)).obj (Over.mk σ)).left)
    (i : Fin (n + 2)) :
    (schemeDeRham ((algSpec (CommRingCat.of k)).obj (op A))).points.δ i (value f τ) =
      value f (SSet.stdSimplex.δ i ≫ τ) :=
  (SSet.stdSimplex.yonedaEquiv_δ_comp (τ ≫ f.left ≫ pullback.fst _ _) i).symm.trans
    (congrArg SSet.yonedaEquiv (Category.assoc _ _ _).symm)

/-- Maps with the same values at vertices are equal. -/
theorem hom_ext_of_value
    (h : ∀ t : (Δ[0] : SSet.{u + 1}) ⟶ ((arrowsOut (operationIncidence X)).obj (Over.mk σ)).left,
      value f t = value f' t) : f = f' := by
  refine Over.OverMorphism.ext (pullback.hom_ext ?_ ((Over.w f).trans (Over.w f').symm))
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun τ => deRham_ext ?_ ?_)
  · have hh : (f.left ≫ pullback.fst _ _) ≫
        (schemeDeRham ((algSpec (CommRingCat.of k)).obj (op A))).proj =
        (f'.left ≫ pullback.fst _ _) ≫
          (schemeDeRham ((algSpec (CommRingCat.of k)).obj (op A))).proj := by
      refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      refine (congrArg (f.left ≫ ·) pullback.condition).trans
        (Eq.trans ?_ (congrArg (f'.left ≫ ·) pullback.condition).symm)
      refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
      exact congrArg (fun g => g ≫ operationTuples.toAlgebras X) ((Over.w f).trans (Over.w f').symm)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hh d) τ
  · rw [vertexOf_app, vertexOf_app]
    have hv := h (SSet.yonedaEquiv.symm (vertexOf τ 0))
    rw [value, value, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at hv
    exact hv

/-- Values equal at the start of an edge are equal at its end. -/
theorem value_δ_zero_eq
    (E : (Δ[1] : SSet.{u + 1}) ⟶ ((arrowsOut (operationIncidence X)).obj (Over.mk σ)).left)
    (h : value f (SSet.stdSimplex.δ 1 ≫ E) = value f' (SSet.stdSimplex.δ 1 ≫ E)) :
    value f (SSet.stdSimplex.δ 0 ≫ E) = value f' (SSet.stdSimplex.δ 0 ≫ E) := by
  rw [← δ_value, ← δ_value] at h ⊢
  exact congrArg _ (deRham_ext ((value_proj f E).trans (value_proj f' E).symm)
    (by rw [vertexOf_zero_one, vertexOf_zero_one, h]))

/-- An edge of tuples and an edge of algebras out of the algebra of its end have a triangle of
tuples with these as first side and as algebras of the last, whose operation there is constant. -/
theorem exists_triangle (a : (operationTuples X).left _⦋1⦌) {t : (animatedAlgebras k) _⦋0⦌}
    (e : SSet.Edge ((operationTuples.toAlgebras X).app _ ((operationTuples X).left.δ 0 a)) t) :
    ∃ T : (operationTuples X).left _⦋2⦌, (operationTuples X).left.δ 2 T = a ∧
      (operationTuples.toAlgebras X).app _ ((operationTuples X).left.δ 0 T) = e.edge ∧
      ∃ ρ, ((operationTuples X).hom ≫ fst _ _).app _ ((operationTuples X).left.δ 0 T) =
        (nerve FactorisationOperation).σ 0 ρ := by
  have := animatedAlgebras.quasicategory k
  have := SSet.quasicategory₂_truncation (E := animatedAlgebras k)
  let q := operationTuples.toAlgebras X
  let a₀ : SSet.Edge (q.app _ ((operationTuples X).left.δ 1 a))
      (q.app _ ((operationTuples X).left.δ 0 a)) :=
    SSet.Edge.mk (q.app _ a) (SSet.δ_naturality_apply q 1 a).symm
      (SSet.δ_naturality_apply q 0 a).symm
  obtain ⟨⟨w, c⟩⟩ := SSet.Truncated.Quasicategory₂.fill21 a₀.toTruncated e.toTruncated
  let c' := SSet.Edge.CompStruct.ofTruncated c
  let o := ((operationTuples X).hom ≫ fst _ _).app _ a
  let τ : (nerve FactorisationOperation.{u + 1} ⊗ animatedAlgebras k) _⦋2⦌ :=
    ((nerve FactorisationOperation.{u + 1} : SSet.{u + 1}).σ 1 o, c'.simplex)
  have hd := isDiscreteLeftFibration_nerveElements (reducedChains (k := k))
    (operationTupleFunctor X)
  have hτ₂ : (nerve FactorisationOperation.{u + 1} ⊗ animatedAlgebras k).δ 2 τ =
      (operationTuples X).hom.app _ a := Prod.ext
    (SSet.δ_comp_σ_succ_apply (S := (nerve FactorisationOperation.{u + 1} : SSet.{u + 1})) 1 o)
    c'.d₂
  have h₀ : (operationTuples X).hom.app _ (vertexOf a 0) = vertexOf τ 0 := by
    rw [← vertexOf_app, ← hτ₂, vertexOf_δ]
    rfl
  obtain ⟨T, ⟨hT, hT₀⟩, -⟩ := hd 2 τ (vertexOf a 0) h₀
  refine ⟨T, hd.simplex_ext ?_ ?_, ?_, ?_⟩
  · exact (SSet.δ_naturality_apply _ _ _).trans ((congrArg _ hT).trans hτ₂)
  · erw [vertexOf_δ]
    exact hT₀
  · refine (SSet.δ_naturality_apply q 0 T).trans ?_
    exact (congrArg (fun z => (animatedAlgebras k).δ 0 z) (congrArg Prod.snd hT)).trans c'.d₀
  · refine ⟨(nerve FactorisationOperation.{u + 1} : SSet.{u + 1}).δ 0 o, ?_⟩
    refine (SSet.δ_naturality_apply ((operationTuples X).hom ≫ fst _ _) 0 T).trans ?_
    refine (congrArg (fun z => (nerve FactorisationOperation.{u + 1} : SSet.{u + 1}).δ 0 z)
      (congrArg Prod.fst hT)).trans ?_
    exact SSet.δ_comp_σ_of_le_apply (S := (nerve FactorisationOperation.{u + 1} : SSet.{u + 1}))
      (i := 0) (j := 0) le_rfl o

end Values

/-- **Maps on the neighbourhood of a tuple to an affine de Rham prestack with the same values at
the points of the tuple are equal.** -/
theorem eq_of_markedValues (A : CommAlgCat.{u} k)
    (σ : (Δ[0] : SSet.{u + 1}) ⟶ (operationTuples X).left)
    (f f' : (arrowsOut (operationIncidence X)).obj (Over.mk σ) ⟶ affineTarget A X)
    (h : ∀ (z : (Δ[0] : SSet.{u + 1}) ⟶ (operationIncidence X).left)
      (hz : z ≫ (operationIncidence X).hom = σ),
      (∃ i, (incidenceElement (SSet.yonedaEquiv z)).obj.2.down.2 =
        (incidenceElement (SSet.yonedaEquiv z)).obj.2.down.1.1 i) →
      mappingFibration.evalSimplex (MappingSimplex.mk (n := op ⦋0⦌) σ f) z hz =
        mappingFibration.evalSimplex (MappingSimplex.mk (n := op ⦋0⦌) σ f') z hz) :
    f = f' := by
  refine hom_ext_of_value f f' fun v => ?_
  obtain ⟨a, ha, z, hz, rfl⟩ := exists_tripleVertex_eq (operationIncidence X) σ v
  let q := operationTuples.toAlgebras X
  let a₁ := SSet.yonedaEquiv a
  let z₁ := SSet.yonedaEquiv z
  have hz₁ : (operationIncidence X).hom.app _ z₁ = (operationTuples X).left.δ 0 a₁ := by
    rw [← SSet.yonedaEquiv_comp, hz, SSet.stdSimplex.yonedaEquiv_δ_comp]
  by_contra hne
  have hp : ∀ g : (arrowsOut (operationIncidence X)).obj (Over.mk σ) ⟶ affineTarget A X,
      (schemeDeRham ((algSpec (CommRingCat.of k)).obj (op A))).proj.app _
        (value g (tripleVertex (operationIncidence X) σ a ha z hz)) =
          q.app _ ((operationTuples X).left.δ 0 a₁) := fun g => by
    refine (value_proj g _).trans (congrArg (fun s => q.app _ s) ?_)
    refine (congrArg SSet.yonedaEquiv ?_).trans
      ((SSet.yonedaEquiv_comp z (operationIncidence X).hom).trans hz₁)
    exact pullback.lift_snd_assoc _ _ _ _
  obtain ⟨t, e, ht, hsep⟩ := exists_edge_separating A _ (hp f) (hp f') hne
  obtain ⟨T, hT₂, hT₀, ρ, hρ⟩ := exists_triangle a₁ e
  have hzb : (operationIncidence X).hom.app _ z₁ =
      (operationTuples X).left.δ 1 ((operationTuples X).left.δ 0 T) := by
    rw [hz₁, ← hT₂]
    exact SSet.δ_comp_δ_apply (S := (operationTuples X).left) (i := 0) (j := 1) zero_le_one T
  obtain ⟨E, hE, hE₁⟩ := exists_incidenceEdge_of_degenerate _ ρ hρ z₁ hzb
  let T' := SSet.yonedaEquiv.symm T
  let E' := SSet.yonedaEquiv.symm E
  have hface : ∀ j : Fin 3, SSet.yonedaEquiv (SSet.stdSimplex.δ j ≫ T') =
      (operationTuples X).left.δ j T := fun j => by
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
  have hT₂' : SSet.stdSimplex.δ 2 ≫ T' = a :=
    SSet.yonedaEquiv.injective ((hface 2).trans hT₂)
  have hstart : SSet.stdSimplex.δ 1 ≫ SSet.stdSimplex.δ 1 ≫ T' = σ := by
    rw [← ha, ← hT₂', ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ T') (SSet.yonedaEquiv.injective (SSet.stdSimplex.ext _ _ fun r => by
      fin_cases r; rfl))
  have hE' : E' ≫ (operationIncidence X).hom = SSet.stdSimplex.δ 0 ≫ T' := by
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hface, hE]
  have hE₁' : SSet.stdSimplex.δ 1 ≫ E' = z := by
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, hE₁]
  let D := triangleEdge (operationIncidence X) σ T' hstart E' hE'
  have hD₁ : SSet.stdSimplex.δ 1 ≫ D = tripleVertex (operationIncidence X) σ a ha z hz :=
    δ_one_triangleEdge hT₂' ha z hE₁' hz
  have halg : ∀ g : (arrowsOut (operationIncidence X)).obj (Over.mk σ) ⟶ affineTarget A X,
      (schemeDeRham ((algSpec (CommRingCat.of k)).obj (op A))).proj.app _ (value g D) = e.edge :=
    fun g => by
      refine (value_proj g D).trans (Eq.trans (congrArg (fun s => q.app _ s) ?_) hT₀)
      refine (congrArg SSet.yonedaEquiv ((pullback.lift_snd_assoc _ _ _ _).trans hE')).trans ?_
      exact hface 0
  -- the far end is reached from the incidence of a label
  refine hsep (value f D) (value f' D) (halg f) (halg f')
    ((δ_value f D 1).trans (congrArg (value f) hD₁))
    ((δ_value f' D 1).trans (congrArg (value f') hD₁)) ?_
  rw [δ_value, δ_value]
  let a₂ := SSet.stdSimplex.δ 1 ≫ T'
  have hend : ∀ g : (Δ[1] : SSet.{u + 1}) ⟶ (operationTuples X).left,
      (operationTuples X).left.δ 0 (SSet.yonedaEquiv g) =
        SSet.yonedaEquiv (SSet.stdSimplex.δ 0 ≫ g) := fun g =>
    (SSet.stdSimplex.yonedaEquiv_δ_comp _ _).symm
  have hcorner : SSet.stdSimplex.δ 0 ≫ a₂ = SSet.stdSimplex.δ 0 ≫ SSet.stdSimplex.δ 0 ≫ T' := by
    simp only [a₂, ← Category.assoc]
    exact congrArg (· ≫ T') (SSet.yonedaEquiv.injective (SSet.stdSimplex.ext _ _ fun r => by
      fin_cases r; rfl))
  have ha₂ : SSet.stdSimplex.δ 1 ≫ a₂ = σ := hstart
  have hz₂ : (SSet.stdSimplex.δ 0 ≫ E') ≫ (operationIncidence X).hom =
      SSet.stdSimplex.δ 0 ≫ a₂ := by
    rw [Category.assoc, hE', hcorner]
  have hD₀ : SSet.stdSimplex.δ 0 ≫ D =
      tripleVertex (operationIncidence X) σ a₂ ha₂ _ hz₂ :=
    δ_zero_triangleEdge rfl ha₂ _ rfl hz₂
  rw [hD₀]
  have hF : IsField (tupleElement ((operationTuples X).left.δ 0 (SSet.yonedaEquiv a₂))).1.2 := by
    rw [tupleElement_ring, hend, hcorner, SSet.stdSimplex.yonedaEquiv_δ_comp, hface]
    have : q.app _ ((operationTuples X).left.δ 0 ((operationTuples X).left.δ 0 T)) = t :=
      (SSet.δ_naturality_apply q 0 _).trans ((congrArg _ hT₀).trans e.tgt_eq)
    exact this.symm ▸ ht
  obtain ⟨M, hM, hM₀, hmark⟩ := exists_markedEdge (SSet.yonedaEquiv a₂)
    (SSet.yonedaEquiv (SSet.stdSimplex.δ 0 ≫ E'))
    ((SSet.yonedaEquiv_comp _ _).symm.trans ((congrArg SSet.yonedaEquiv hz₂).trans (hend a₂).symm))
    hF
  let M' := SSet.yonedaEquiv.symm M
  let T'' := SSet.stdSimplex.σ 0 ≫ a₂
  have hdeg : ∀ j : Fin 2, SSet.stdSimplex.δ (⟨j.1, by omega⟩ : Fin 3) ≫ T'' = a₂ := fun j => by
    simp only [T'', ← Category.assoc]
    refine (congrArg (· ≫ a₂) ?_).trans (Category.id_comp _)
    refine SSet.yonedaEquiv.injective (SSet.stdSimplex.ext _ _ fun r => ?_)
    fin_cases j <;> fin_cases r <;> rfl
  have hstart' : SSet.stdSimplex.δ 1 ≫ SSet.stdSimplex.δ 1 ≫ T'' = σ := by
    rw [show SSet.stdSimplex.δ (1 : Fin 3) ≫ T'' = a₂ from hdeg 1]
    exact ha₂
  have hM' : M' ≫ (operationIncidence X).hom = SSet.stdSimplex.δ 0 ≫ T'' := by
    refine SSet.yonedaEquiv.injective ?_
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hM]
    exact congrArg SSet.yonedaEquiv (hdeg 0).symm
  let zl := SSet.stdSimplex.δ 1 ≫ M'
  have hzl : zl ≫ (operationIncidence X).hom = σ := by
    rw [Category.assoc, hM', show SSet.stdSimplex.δ (0 : Fin 3) ≫ T'' = a₂ from hdeg 0]
    exact ha₂
  let c := SSet.stdSimplex.δ 2 ≫ T''
  have hc : c = SSet.stdSimplex.isTerminalObj₀.from _ ≫ σ := by
    rw [← ha₂]
    simp only [c, T'', ← Category.assoc]
    exact congrArg (· ≫ a₂) (SSet.yonedaEquiv.injective (SSet.stdSimplex.ext _ _ fun r => by
      fin_cases r <;> rfl))
  have hc₁ : SSet.stdSimplex.δ 1 ≫ c = σ := by
    rw [hc, ← Category.assoc, show SSet.stdSimplex.δ 1 ≫ SSet.stdSimplex.isTerminalObj₀.from _ =
      𝟙 _ from SSet.stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp]
  have hzl' : zl ≫ (operationIncidence X).hom = SSet.stdSimplex.δ 0 ≫ c := by
    rw [hzl, hc, ← Category.assoc, show SSet.stdSimplex.δ 0 ≫
      SSet.stdSimplex.isTerminalObj₀.from _ = 𝟙 _ from SSet.stdSimplex.isTerminalObj₀.hom_ext _ _,
      Category.id_comp]
  let G := triangleEdge (operationIncidence X) σ T'' hstart' M' hM'
  have hG₁ : SSet.stdSimplex.δ 1 ≫ G = tripleVertex (operationIncidence X) σ c hc₁ zl hzl' :=
    δ_one_triangleEdge rfl hc₁ zl rfl hzl'
  have hG₀ : SSet.stdSimplex.δ 0 ≫ G =
      tripleVertex (operationIncidence X) σ a₂ ha₂ _ hz₂ := by
    refine δ_zero_triangleEdge (hdeg 1) ha₂ _ (SSet.yonedaEquiv.injective ?_) hz₂
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, hM₀]
  rw [← hG₀]
  refine value_δ_zero_eq f f' G ?_
  rw [hG₁, constantTriple_eq (operationIncidence X) zl hzl c hc hc₁ hzl']
  have hl : ∃ i, (incidenceElement (SSet.yonedaEquiv zl)).obj.2.down.2 =
      (incidenceElement (SSet.yonedaEquiv zl)).obj.2.down.1.1 i := by
    rw [show SSet.yonedaEquiv zl = (operationIncidence X).left.δ 1 M by
      rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]]
    exact hmark
  have hev := congrArg (fun w => (pullback.fst
    (schemeDeRham ((algSpec (CommRingCat.of k)).obj (op A))).proj q).app _ w) (h zl hzl hl)
  refine Eq.trans ?_ (hev.trans ?_)
  · refine Eq.trans (congrArg SSet.yonedaEquiv ?_) (SSet.yonedaEquiv_comp _ _)
    simp only [Category.assoc]
    rfl
  · refine Eq.trans (SSet.yonedaEquiv_comp _ _).symm (congrArg SSet.yonedaEquiv ?_)
    simp only [Category.assoc]
    rfl

end LanglandsTheory.MarkedDetermined

end
