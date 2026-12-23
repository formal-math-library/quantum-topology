import Canon.Lemmas.Algebra.Homology.DerivedCategory.ConeBounds
import Canon.Lemmas.InfinityCat.DerivedCategory.HomotopyCategory
import Canon.Lemmas.InfinityCat.RightComplete.LiftingEdge
import Canon.Lemmas.InfinityCat.RightComplete.TopEvaluation

/-!
# The covers of the derived infinity-category

An edge is a cover in degree `k` when its source has no cohomology above `k` and it is an
isomorphism on cohomology in degrees at most `k`.  These covers form a cover system: they exist by
truncation, compose by functoriality, and final horns at them fill since they lift morphisms out of
complexes without cohomology above `k`.

## Main definitions and results

* `InfinityCat.RightCompleteness.Cover`, `InfinityCat.RightCompleteness.connectiveTo`
* `InfinityCat.RightCompleteness.isCoverSystem_derived`
-/

universe w v u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet CochainComplex.HomComplex
  EnrichedDGCategory

noncomputable section

namespace CochainComplex

variable {A : Type u} [Category.{v} A] [Abelian A] {K L : CochainComplex A ℤ}

attribute [local instance] HasDerivedCategory.standard

/-- A map whose cone has no cohomology up to `a` is an isomorphism on cohomology up to `a`. -/
theorem isIso_homologyMap_of_isGE_mappingCone (φ : K ⟶ L) (b i : ℤ) (hi : i < b)
    [(mappingCone φ).IsGE b] : IsIso (HomologicalComplex.homologyMap φ i) := by
  have hT := DerivedCategory.mappingCone_triangle_distinguished φ
  have h : ∀ j < b, IsZero ((mappingCone φ).homology j) := fun j hj =>
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).1 (exactAt_of_isGE _ b j hj)
  have : Mono (HomologicalComplex.homologyMap φ i) :=
    (homologyMap_exact₁_of_distTriang _ hT (i - 1) i (by omega)).mono_g
      ((h (i - 1) (by omega)).eq_of_src _ _)
  have : Epi (HomologicalComplex.homologyMap φ i) :=
    (homologyMap_exact₂_of_distTriang _ hT i).epi_f ((h i hi).eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

end CochainComplex

namespace InfinityCat.RightCompleteness

open DerivedHo

variable {A : Type u} [Category.{v} A] [Abelian A]

variable (A) in
/-- Cohomology in degree `i` on the homotopy category of the derived infinity-category. -/
def homologyAt (i : ℤ) :
    ((truncation 2).obj (derivedInfinityCategory A)).HomotopyCategory ⥤ A :=
  toHomotopy A ⋙ HomotopyCategory.homologyFunctor A _ i

/-- An edge is invertible on cohomology in a degree exactly when its chain map is. -/
theorem isIso_homologyAt_iff {x y : (derivedInfinityCategory A) _⦋0⦌} (e : Edge x y)
    {φ : complexOf x ⟶ complexOf y} (h : e.edge.1 = DGNerve.chainEdge φ) (i : ℤ) :
    IsIso ((homologyAt A i).map (Truncated.HomotopyCategory.homMk e.toTruncated)) ↔
      IsIso (HomologicalComplex.homologyMap φ i) := by
  erw [CategoryTheory.Functor.comp_map, toHomotopy_map e h]
  exact NatIso.isIso_map_iff (HomotopyCategory.homologyFunctorFactors A (ComplexShape.up ℤ) i) φ

variable (A) in
/-- The objects without cohomology above `k`. -/
def connectiveTo (k : ℤ) : Set ((derivedInfinityCategory A) _⦋0⦌) :=
  {x | (complexOf x).IsLE k}

variable (A) in
/-- The edge has source without cohomology above `k` and is invertible on cohomology up to `k`. -/
def Cover (k : ℤ) (e : (derivedInfinityCategory A) _⦋1⦌) : Prop :=
  (derivedInfinityCategory A).δ 1 e ∈ connectiveTo A k ∧ ∀ i ≤ k,
    IsIso ((homologyAt A i).map (Truncated.HomotopyCategory.homMk
      (Edge.mk (X := derivedInfinityCategory A) e rfl rfl).toTruncated))

/-- The condition of a cover, read between given ends. -/
theorem cover_iff {x y : (derivedInfinityCategory A) _⦋0⦌} (k : ℤ) (e : Edge x y) :
    Cover A k e.edge ↔ x ∈ connectiveTo A k ∧ ∀ i ≤ k,
      IsIso ((homologyAt A i).map (Truncated.HomotopyCategory.homMk e.toTruncated)) := by
  have key : ∀ (s : (derivedInfinityCategory A) _⦋1⦌) (a b : (derivedInfinityCategory A) _⦋0⦌)
      (ha : (derivedInfinityCategory A).δ 1 s = a) (hb : (derivedInfinityCategory A).δ 0 s = b),
      Cover A k s ↔ a ∈ connectiveTo A k ∧ ∀ i ≤ k, IsIso ((homologyAt A i).map
        (Truncated.HomotopyCategory.homMk (Edge.mk s ha hb).toTruncated)) := by
    rintro s a b rfl rfl
    exact Iff.rfl
  exact key e.edge x y e.src_eq e.tgt_eq

/-- A lifting edge may be read between equal objects. -/
theorem isLiftingEdge_congr {V V' X₁ X₁' X₂ X₂' : ChainComplex A ℤ} (hV : V = V') (h₁ : X₁ = X₁')
    (h₂ : X₂ = X₂') {e : (hom (k := ℤ) X₁ X₂).X 0} {e' : (hom (k := ℤ) X₁' X₂').X 0}
    (he : HEq e e') (h : DGNerve.IsLiftingEdge e' V') : DGNerve.IsLiftingEdge e V := by
  subst hV h₁ h₂
  obtain rfl := eq_of_heq he
  exact h

/-- A final horn whose last edge is a cover fills when its first vertex is connective. -/
theorem exists_filler_of_cover (k : ℤ) (n : ℕ)
    (σ : (Λ[n + 2, Fin.last (n + 2)] : SSet.{max u v}) ⟶ derivedInfinityCategory A)
    (hσ : Cover A k (σ.app _ (NerveCone.lastEdge n)))
    (h₀ : σ.app _ (firstVertex n) ∈ connectiveTo A k) :
    ∃ l : Δ[n + 2] ⟶ derivedInfinityCategory A, Λ[n + 2, Fin.last (n + 2)].ι ≫ l = σ := by
  let τ := σ ≫ (fullSubcomplex (dgNerve ℤ (ChainComplex A ℤ))
    {x | IsFibrantComplex A (x.obj 0)}).ι
  let s := σ.app _ (NerveCone.lastEdge n)
  let x₁ := (derivedInfinityCategory A).δ 1 s
  let x₂ := (derivedInfinityCategory A).δ 0 s
  obtain ⟨φ, hφ⟩ := exists_eq_chainEdge (Edge.mk (X := derivedInfinityCategory A) s rfl rfl)
  have hφ' : s.1 = DGNerve.chainEdge φ := hφ
  have : (complexOf x₁).IsKInjective := isKInjective_derivedUnderlying _
  have : (complexOf x₂).IsKInjective := isKInjective_derivedUnderlying _
  have : (complexOf x₁).IsLE k := hσ.1
  have : (complexOf (σ.app _ (firstVertex n))).IsLE k := h₀
  let i₁ := DGNerve.Horn.innerVertices n (Fin.last n)
  have hcov : DGNerve.Horn.CoveredChain (Fin.last (n + 2)) i₁ (Fin.last (n + 2))
      (Fin.elim0 : Fin 0 → Fin (n + 3)) :=
    ⟨0, Fin.last_pos.ne, DGNerve.Horn.innerVertices_ne_zero _ _, Fin.last_pos.ne',
      fun t => t.elim0⟩
  have hch : DGNerve.IsChain i₁ (Fin.last (n + 2)) (Fin.elim0 : Fin 0 → Fin (n + 3)) :=
    ⟨Fin.le_last _, fun t => t.elim0, fun t => t.elim0, fun t => t.elim0⟩
  have hs : DGNerve.Horn.value τ ⟨_, DGNerve.Horn.monotone_tuple hch⟩ hcov.tuple = s.1 := by
    refine congrArg (τ.app (op ⦋1⦌)) (Subtype.ext (stdSimplex.objEquiv.injective ?_))
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun a => ?_))
    match a with
    | 0 => exact Fin.ext (by simp [NerveCone.lastEdge, DGNerve.Horn.tuple, i₁,
        DGNerve.Horn.innerVertices]; rfl)
    | 1 => exact Fin.ext (by simp [NerveCone.lastEdge, DGNerve.Horn.tuple]; rfl)
  have hobj := (DGNerve.Horn.value_obj τ _ hcov.tuple).symm.trans (congrArg (·.obj) hs)
  have hv₁ : DGNerve.Horn.vertex τ i₁ = derivedUnderlying A x₁ := congrFun hobj 0
  have hv₂ : DGNerve.Horn.vertex τ (Fin.last (n + 2)) = derivedUnderlying A x₂ := congrFun hobj 1
  have he : HEq (DGNerve.Horn.finalEdge τ) (Cochain.ofHom φ : Cochain _ _ 0) := by
    rw [DGNerve.Horn.finalEdge, DGNerve.Horn.chainValue, dif_pos ⟨hch, hcov⟩,
      ← DGNerve.chainEdge_f φ]
    refine (cast_heq _ _).trans (DGNerve.Simplex.f_heq ?_ rfl rfl (funext fun t => t.elim0) _ _)
    rw [DGNerve.Horn.simplex, DGNerve.Simplex.castObj_eq, hs, hφ']
  have hv₀ : DGNerve.Horn.vertex τ 0 = derivedUnderlying A (σ.app _ (firstVertex n)) :=
    congrArg (fun z => DGNerve.Simplex.obj z 0)
      (congrArg (τ.app (op ⦋0⦌)) (show _ = firstVertex n from Subtype.ext
        (stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
          (OrderHom.ext _ _ (funext fun a => rfl))))))
  obtain ⟨f, hf⟩ := DGNerve.Horn.exists_final_filler τ
    (isLiftingEdge_congr hv₀ hv₁ hv₂ he (isLiftingEdge φ k fun i hi =>
      (isIso_homologyAt_iff _ hφ i).1 (hσ.2 i hi)))
  have hι : Λ[n + 2, Fin.last (n + 2)].ι ≫ SSet.yonedaEquiv.symm f = τ := by
    refine NatTrans.ext (funext fun ⟨⟨l⟩⟩ => ?_)
    ext ⟨g, hg⟩
    obtain ⟨g, rfl⟩ := stdSimplex.objEquiv.symm.surjective g
    obtain ⟨p, hp, hp'⟩ := (mem_horn_iff_notMem_range _ _).1 hg
    exact hf g.toOrderHom ⟨p, hp, fun a ha => hp' ⟨a, ha⟩⟩
  have hfib : ∀ a : Fin (n + 3), IsFibrantComplex A (f.obj a) := fun a => by
    have hz : DGNerve.Horn.value τ (OrderHom.const (Fin 1) a) (DGNerve.Horn.covered_const a) =
        (σ.app (op ⦋0⦌) ⟨stdSimplex.objEquiv.symm
          (SimplexCategory.Hom.mk (OrderHom.const (Fin 1) a)), by
            rw [horn_obj_eq_univ _ 0 (by omega)]; trivial⟩).1 := rfl
    have h := congrArg (·.obj 0)
      ((hf (OrderHom.const (Fin 1) a) (DGNerve.Horn.covered_const a)).trans hz)
    exact (congrArg (IsFibrantComplex A) h).mpr (isFibrantComplex_derivedUnderlying _)
  refine ⟨Subcomplex.lift (SSet.yonedaEquiv.symm f) ?_, (cancel_mono (fullSubcomplex
    (dgNerve ℤ (ChainComplex A ℤ)) {x | IsFibrantComplex A (x.obj 0)}).ι).1 ?_⟩
  · rintro ⟨⟨l⟩⟩ _ ⟨g, rfl⟩ a
    exact hfib (((stdSimplex.objEquiv g).toOrderHom) (a.toOrderHom 0))
  · exact (Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (Subcomplex.lift_ι _ _)).trans hι)

/-- Each object has covers. -/
theorem exists_cover [IsGrothendieckAbelian.{w} A] (k : ℤ)
    (x : (derivedInfinityCategory A) _⦋0⦌) :
    ∃ e, Cover A k e ∧ (derivedInfinityCategory A).δ 0 e = x := by
  have := isKInjective_derivedUnderlying x
  obtain ⟨K, ψ, hK, hK', hKLE, hcone⟩ :=
    CochainComplex.exists_truncation_mappingCone.{w} (complexOf x) k (k + 1) rfl
  let E := ChainComplex.cochainComplexEquivalence A
  have hfib : IsFibrantComplex A (E.inverse.obj K) :=
    (isFibrantComplex_iff_rlp _).2 ((MorphismProperty.arrow_mk_iso_iff _
      (Arrow.isoMk (E.counitIso.app K) (Iso.refl _) ((isZero_zero _).eq_of_tgt _ _))).2
      ((CochainComplex.rlp_zero_iff_isKInjective _).2 ⟨hK, hK'⟩))
  let x' : (derivedInfinityCategory A) _⦋0⦌ :=
    ⟨(nerveToDGNerve ℤ (ChainComplex A ℤ)).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (ZeroCycles.mk (E.inverse.obj K))), fun _ => hfib⟩
  let i : complexOf x' ≅ K := E.counitIso.app K
  obtain ⟨g, hg⟩ := DerivedHo.exists_edge (x := x') (y := x) (i.hom ≫ ψ)
  refine ⟨g.edge, (cover_iff k g).2 ⟨?_, fun j hj => (isIso_homologyAt_iff g hg j).2 ?_⟩,
    g.tgt_eq⟩
  · exact (CochainComplex.isLE_iff _ _).2 fun j hj =>
      ((CochainComplex.isLE_iff _ _).1 hKLE j hj).of_iso i.symm
  · have := CochainComplex.isIso_homologyMap_of_isGE_mappingCone ψ (k + 1) j (by omega)
    rw [HomologicalComplex.homologyMap_comp]
    infer_instance

/-- A cover factors through a later one by a cover. -/
theorem cover_of_comp {k l : ℤ} (h : k ≤ l) (t : (derivedInfinityCategory A) _⦋2⦌)
    (h₁ : Cover A k ((derivedInfinityCategory A).δ 1 t))
    (h₀ : Cover A l ((derivedInfinityCategory A).δ 0 t)) :
    Cover A k ((derivedInfinityCategory A).δ 2 t) := by
  obtain ⟨x₀, x₁, x₂, e₀₁, e₁₂, e₀₂, c, rfl⟩ :=
    Edge.CompStruct.exists_of_simplex (X := derivedInfinityCategory A) t
  rw [c.d₁, cover_iff] at h₁
  rw [c.d₀, cover_iff] at h₀
  rw [c.d₂, cover_iff]
  refine ⟨h₁.1, fun i hi => ?_⟩
  have := h₁.2 i hi
  have := h₀.2 i (hi.trans h)
  have hc := congrArg (homologyAt A i).map
    (Truncated.HomotopyCategory.homMk_comp_homMk c.toTruncated)
  rw [Functor.map_comp] at hc
  exact IsIso.of_isIso_fac_right hc

variable (A) in
/-- The covers form a cover system. -/
theorem isCoverSystem_derived [IsGrothendieckAbelian.{w} A] :
    IsCoverSystem (connectiveTo A) (Cover A) where
  mono k l h x hx := by
    have : (complexOf x).IsLE k := hx
    exact CochainComplex.isLE_of_le (complexOf x) k l h
  src_mem h := h.1
  exists_cover := exists_cover.{w}
  of_comp := cover_of_comp
  fill k n σ hσ h₀ := exists_filler_of_cover k n σ hσ (h₀ _ (Fin.last_pos.ne))

end InfinityCat.RightCompleteness

end
