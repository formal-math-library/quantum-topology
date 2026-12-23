import Canon.Lemmas.InfinityCat.ArrowLifting
import Canon.Lemmas.InfinityCat.ModuleUnit.MarkedMaps
import Canon.Lemmas.InfinityCat.ModuleUnit.SelfDomain

/-!
# Lifts of pairs of an object of the algebra and of the module

For a module `(s, r)` over `q`, a coCartesian edge of the module that forgets a point made from a
first marked one gives a pair of an object of `q`, as a module over itself, namely its image in
`q`, and of an object of the module, its end.  This map to the domain of bilinear functors is an
inner fibration over the sets with two marked points that preserves coCartesian edges.

## Main definitions and results

* `InfinityCat.promotedLifts`, `InfinityCat.promotedLifts.toDomain`.
* `InfinityCat.promotedLifts.exists_lift_of_homotopy`
* `InfinityCat.promotedLifts.innerFibration_toDomain`
* `InfinityCat.promotedLifts.isCoCartesianEdge_toDomain`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {V M : SSet.{u}} {q : V ⟶ NFin.{u}} {s : M ⟶ NMarked.{u} Unit} {r : M ⟶ V}

/-- The coCartesian edges of the module that forget the point made from a first marked one. -/
noncomputable abbrev promotedLifts (s : M ⟶ NMarked.{u} Unit) : SSet.{u} :=
  TransformationArrows s MarkedFin.forgetPromoted

namespace promotedLifts

/-- The set with two marked points. -/
noncomputable abbrev toBase (s : M ⟶ NMarked.{u} Unit) :
    promotedLifts s ⟶ NMarked.{u} (Fin 2) :=
  TransformationArrows.toBase s MarkedFin.forgetPromoted

/-- The edge, as a homotopy. -/
noncomputable abbrev homotopy (s : M ⟶ NMarked.{u} Unit) : promotedLifts s ⊗ Δ[1] ⟶ M :=
  TransformationArrows.homotopy s MarkedFin.forgetPromoted

/-- The homotopy lies over forgetting the promoted point. -/
theorem homotopy_comp (s : M ⟶ NMarked.{u} Unit) :
    homotopy s ≫ s = toBase s ▷ Δ[1] ≫ nerveHomotopy MarkedFin.forgetPromoted :=
  TransformationArrows.homotopy_comp s MarkedFin.forgetPromoted

variable (h : IsCommutativeModule q s r)
include h

/-- The image of the edge in the algebra lies over forgetting a marked point. -/
theorem homotopy_comp_algebra :
    (homotopy s ≫ r) ≫ q = (toBase s ≫ NMarked.relabel NMarked.keepFst) ▷ Δ[1] ≫
      nerveHomotopy MarkedFin.forgetMarked := by
  rw [Category.assoc, h.comp_eq, ← Category.assoc, homotopy_comp]
  refine (Category.assoc _ _ _).trans
    ((congrArg (toBase s ▷ Δ[1] ≫ ·) NMarked.forgetPromoted_collapse).trans ?_)
  exact (comp_whiskerRight_assoc _ _ _ _).symm

/-- The image of the edge in the algebra, an object of `q` as a module over itself. -/
noncomputable def toSelf : promotedLifts s ⟶ selfModule q :=
  TransformationArrows.mk (homotopy s ≫ r) (toBase s ≫ NMarked.relabel NMarked.keepFst)
    (homotopy_comp_algebra h) fun k => by
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    exact h.isCoCartesianEdge_map _ (TransformationArrows.isCoCartesianEdge_homotopy s _ k)

/-- The edge of the image. -/
theorem toSelf_homotopy : toSelf h ▷ Δ[1] ≫ selfModule.homotopy q = homotopy s ≫ r :=
  TransformationArrows.mk_homotopy _ _ _ _

/-- The set of the image. -/
theorem toSelf_toBase :
    toSelf h ≫ selfModule.toBase q = toBase s ≫ NMarked.relabel NMarked.keepFst :=
  TransformationArrows.mk_toBase _ _ _ _

/-- The image in the algebra of the image. -/
theorem toSelf_toAlgebra :
    toSelf h ≫ selfModule.toAlgebra q = ι₁ ≫ homotopy s ≫ r := by
  rw [← selfModule.ι₁_homotopy, ← ι₁_comp_assoc, toSelf_homotopy]

omit h in
/-- The edge of the module ends over the second marked point. -/
theorem ι₁_homotopy_comp :
    (ι₁ ≫ homotopy s) ≫ s = toBase s ≫ NMarked.relabel NMarked.keepSnd := by
  rw [Category.assoc, homotopy_comp]
  refine (ι₁_comp_assoc (toBase s) _).trans ?_
  exact congrArg (toBase s ≫ ·) (ι₁_nerveHomotopy MarkedFin.forgetPromoted)

/-- The pair given by an edge. -/
noncomputable def toDomain : promotedLifts s ⟶ selfDomain q s r :=
  pullback.lift (pullback.lift (toSelf h) (toBase s) (toSelf_toBase h))
    (pullback.lift (ι₁ ≫ homotopy s) (toBase s) (ι₁_homotopy_comp (s := s))) (by
      simp only [overIndex, comp_lift, pullback.lift_fst_assoc, pullback.lift_snd]
      rw [toSelf_toAlgebra, Category.assoc])

/-- The first variable of the pair. -/
@[reassoc]
theorem toDomain_fstVar : toDomain h ≫ selfDomain.fstVar q s r = toSelf h :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ pullback.fst _ _) (pullback.lift_fst _ _ _)).trans (pullback.lift_fst _ _ _))

/-- The second variable of the pair. -/
@[reassoc]
theorem toDomain_sndVar : toDomain h ≫ selfDomain.sndVar q s r = ι₁ ≫ homotopy s :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ pullback.fst _ _) (pullback.lift_snd _ _ _)).trans (pullback.lift_fst _ _ _))

/-- The set of the pair. -/
@[reassoc]
theorem toDomain_toBase : toDomain h ≫ selfDomain.toBase q s r = toBase s :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ pullback.snd _ _) (pullback.lift_fst _ _ _)).trans (pullback.lift_snd _ _ _))

/-- Coherently, the pair preserves coCartesian edges. -/
theorem isCoCartesianEdge_toDomain (e : (promotedLifts s) _⦋1⦌)
    (he : IsCoCartesianEdge (toBase s) e) :
    IsCoCartesianEdge (selfDomain.toBase q s r) ((toDomain h).app _ e) := by
  have : Quasicategory (NMarked.{u} Unit) := inferInstanceAs (Quasicategory (nerve _))
  have hs := h.isCoCartesianFibration
  replace he := (TransformationArrows.isCoCartesianEdge_toBase_iff hs e).1 he
  replace he : IsCoCartesianEdge s ((ι₀ ≫ homotopy s).app _ e) :=
    (congrArg (fun φ : promotedLifts s ⟶ M => IsCoCartesianEdge s (φ.app _ e))
      (TransformationArrows.ι₀_homotopy s MarkedFin.forgetPromoted)).mpr he
  refine selfDomain.isCoCartesianEdge h ?_ ?_
  · rw [selfModule.isCoCartesianEdge_toBase_iff h.isSymmetricMonoidal.isCoCartesianFibration]
    have e₁ : toDomain h ≫ selfDomain.fstVar q s r ≫ selfModule.arrow q ≫ arrowEnd V 0 =
        (ι₀ ≫ homotopy s) ≫ r := by
      rw [toDomain_fstVar_assoc]
      refine (congrArg (toSelf h ≫ ·)
        (TransformationArrows.ι₀_homotopy q MarkedFin.forgetMarked).symm).trans ?_
      refine (ι₀_comp_assoc _ _).symm.trans ?_
      rw [Category.assoc]
      exact congrArg (ι₀ ≫ ·) (toSelf_homotopy h)
    exact (congrArg (fun φ : promotedLifts s ⟶ V => IsCoCartesianEdge q (φ.app _ e)) e₁).mpr
      (h.isCoCartesianEdge_map _ he)
  · exact (congrArg (fun φ : promotedLifts s ⟶ M => IsCoCartesianEdge s (φ.app _ e))
      (toDomain_sndVar h)).mpr (isCoCartesianEdge_app_end hs.1 (homotopy s) e he
        (TransformationArrows.isCoCartesianEdge_homotopy s _))

omit h in
/-- Where the edge behind a pair lies in the algebra and the marked sets. -/
noncomputable def pairHomotopy (q : V ⟶ NFin.{u}) (s : M ⟶ NMarked.{u} Unit) (r : M ⟶ V) :
    selfDomain q s r ⊗ Δ[1] ⟶ algebraOverMarked q Unit :=
  pullback.lift (selfDomain.fstVar q s r ▷ Δ[1] ≫ selfModule.homotopy q)
    (selfDomain.toBase q s r ▷ Δ[1] ≫ nerveHomotopy MarkedFin.forgetPromoted) (by
    refine (Category.assoc _ _ _).trans (Eq.trans ?_
      ((congrArg (selfDomain.toBase q s r ▷ Δ[1] ≫ ·) NMarked.forgetPromoted_collapse).symm.trans
        (Category.assoc _ _ _).symm))
    refine (congrArg (selfDomain.fstVar q s r ▷ Δ[1] ≫ ·)
      (TransformationArrows.homotopy_comp q MarkedFin.forgetMarked)).trans ?_
    refine ((comp_whiskerRight_assoc _ _ _ _).symm.trans ?_).trans
      (comp_whiskerRight_assoc _ _ _ _)
    exact congrArg (fun φ => φ ▷ Δ[1] ≫ nerveHomotopy MarkedFin.forgetMarked)
      (bilinearDomain.fstVar_comp (selfModule.toBase q) (selfModule.toAlgebra q) s r))

omit h in
/-- The homotopy behind a pair lies over forgetting the promoted point. -/
theorem pairHomotopy_snd :
    pairHomotopy q s r ≫ pullback.snd _ _ =
      selfDomain.toBase q s r ▷ Δ[1] ≫ nerveHomotopy MarkedFin.forgetPromoted :=
  pullback.lift_snd _ _ _

/-- The edge lies over the homotopy behind its pair. -/
theorem toDomain_pairHomotopy :
    toDomain h ▷ Δ[1] ≫ pairHomotopy q s r = homotopy s ≫ h.toAlgebraOver := by
  apply pullback.hom_ext
  · simp only [pairHomotopy, Category.assoc, pullback.lift_fst]
    rw [← comp_whiskerRight_assoc, toDomain_fstVar, toSelf_homotopy]
  · simp only [pairHomotopy, Category.assoc, pullback.lift_snd]
    refine (comp_whiskerRight_assoc _ _ _ _).symm.trans ?_
    rw [toDomain_toBase, homotopy_comp]
    rfl

/-- The end of the homotopy behind a pair is the image of its second variable. -/
theorem ι₁_pairHomotopy :
    ι₁ ≫ pairHomotopy q s r = selfDomain.sndVar q s r ≫ h.toAlgebraOver := by
  apply pullback.hom_ext
  · simp only [pairHomotopy, Category.assoc, pullback.lift_fst]
    rw [ι₁_comp_assoc, selfModule.ι₁_homotopy]
    exact (bilinearDomain.sndVar_comp_algebra (selfModule.toBase q) (selfModule.toAlgebra q)
      s r).symm
  · simp only [pairHomotopy, Category.assoc, pullback.lift_snd]
    refine ((ι₁_comp_assoc (selfDomain.toBase q s r) _).trans
      (congrArg (selfDomain.toBase q s r ≫ ·)
        (ι₁_nerveHomotopy MarkedFin.forgetPromoted))).trans ?_
    exact (bilinearDomain.sndVar_comp (selfModule.toBase q) (selfModule.toAlgebra q) s r).symm

/-- A homotopy with coCartesian components over the one behind a family of pairs, ending at
its second variable, is a family of edges with these pairs. -/
theorem exists_lift_of_homotopy {K : SSet.{u}} (b : K ⟶ selfDomain q s r) (H : K ⊗ Δ[1] ⟶ M)
    (hH : H ≫ h.toAlgebraOver = b ▷ Δ[1] ≫ pairHomotopy q s r)
    (hH₁ : ι₁ ≫ H = b ≫ selfDomain.sndVar q s r)
    (hv : ∀ k, IsCoCartesianEdge s (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H))) :
    ∃ L : K ⟶ promotedLifts s, L ▷ Δ[1] ≫ homotopy s = H ∧
      L ≫ toBase s = b ≫ selfDomain.toBase q s r ∧ L ≫ toDomain h = b := by
  have hHs : H ≫ s = (b ≫ selfDomain.toBase q s r) ▷ Δ[1] ≫
      nerveHomotopy MarkedFin.forgetPromoted := by
    refine (congrArg (H ≫ ·) h.toAlgebraOver_snd.symm).trans ?_
    rw [reassoc_of% hH]
    refine (congrArg (b ▷ Δ[1] ≫ ·) pairHomotopy_snd).trans ?_
    exact (comp_whiskerRight_assoc _ _ _ _).symm
  let L := TransformationArrows.mk H (b ≫ selfDomain.toBase q s r) hHs hv
  have hL : L ▷ Δ[1] ≫ homotopy s = H := TransformationArrows.mk_homotopy _ _ _ _
  have hLb : L ≫ toBase s = b ≫ selfDomain.toBase q s r := TransformationArrows.mk_toBase _ _ _ _
  refine ⟨L, hL, hLb, (selfDomain.isPullback h).hom_ext ?_ ?_⟩
  · rw [Category.assoc, toDomain_sndVar, ← ι₁_comp_assoc, hL, hH₁]
  · refine pullback.hom_ext (TransformationArrows.hom_ext ?_ ?_) ?_
    · simp only [Category.assoc]
      change (L ≫ toDomain h ≫ selfDomain.fstVar q s r) ▷ Δ[1] ≫ _ =
        (b ≫ selfDomain.fstVar q s r) ▷ Δ[1] ≫ _
      rw [toDomain_fstVar]
      refine (comp_whiskerRight_assoc _ _ _ _).trans
        (Eq.trans ?_ (comp_whiskerRight_assoc _ _ _ _).symm)
      refine (congrArg (L ▷ Δ[1] ≫ ·) (toSelf_homotopy h)).trans ?_
      rw [← Category.assoc, hL]
      refine (congrArg (H ≫ ·) (pullback.lift_fst r s h.comp_eq).symm).trans ?_
      rw [reassoc_of% hH]
      simp only [pairHomotopy, pullback.lift_fst]
    · simp only [Category.assoc]
      change L ≫ (toDomain h ≫ selfDomain.fstVar q s r) ≫ _ = b ≫ selfDomain.fstVar q s r ≫ _
      rw [toDomain_fstVar]
      refine (congrArg (L ≫ ·) (toSelf_toBase h)).trans ?_
      rw [← Category.assoc, hLb, Category.assoc]
      exact congrArg (b ≫ ·)
        (bilinearDomain.fstVar_comp (selfModule.toBase q) (selfModule.toAlgebra q) s r).symm
    · simp only [Category.assoc]
      change L ≫ toDomain h ≫ selfDomain.toBase q s r = b ≫ selfDomain.toBase q s r
      rw [toDomain_toBase, hLb]

/-- The map to the pairs is an inner fibration. -/
theorem innerFibration_toDomain : InnerFibration (toDomain h) := by
  have := h.isIsofibration.2.2.1
  refine ⟨?_⟩
  rintro _ _ _ ⟨i, h0, hn⟩
  refine ⟨fun {σ b} sq => ?_⟩
  let A := (Λ[_, i] : (Δ[_] : SSet.{u}).Subcomplex)
  have hA : innerAnodyneExtensions A.ι := by
    rw [innerAnodyneExtensions_eq_llp_rlp]
    exact MorphismProperty.le_llp_rlp _ _ (horn_ι_mem_innerHornInclusions h0 hn)
  obtain ⟨l, hl₁, hl₂, hl₃⟩ := exists_lift_arrows_inner (q := h.toAlgebraOver) A hA
    (lift (snd _ _) (fst _ _) ≫ σ ▷ Δ[1] ≫ homotopy s) (b ≫ selfDomain.sndVar q s r)
    (lift (snd _ _) (fst _ _) ≫ b ▷ Δ[1] ≫ pairHomotopy q s r)
    (by
      rw [← sq.w_assoc, toDomain_sndVar h, ← ι₁_comp_assoc, ← Category.assoc, comp_lift, lift_snd,
        lift_fst]
      rfl)
    (by
      have e : Δ[1] ◁ A.ι ≫ lift (snd _ _) (fst _ _) = lift (snd _ _) (fst _ _) ≫ A.ι ▷ Δ[1] :=
        CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
      rw [reassoc_of% e, ← comp_whiskerRight_assoc, ← sq.w, comp_whiskerRight_assoc,
        toDomain_pairHomotopy]
      simp only [Category.assoc])
    (by
      rw [← Category.assoc (lift (SSet.const _) _), comp_lift, lift_snd, lift_fst]
      change (b ≫ _) ≫ _ = ι₁ ≫ b ▷ Δ[1] ≫ _
      rw [ι₁_comp_assoc, ι₁_pairHomotopy h, Category.assoc])
  let H : _ ⊗ Δ[1] ⟶ M := lift (snd _ _) (fst _ _) ≫ l
  have hH : A.ι ▷ Δ[1] ≫ H = σ ▷ Δ[1] ≫ homotopy s := by
    have e : A.ι ▷ Δ[1] ≫ lift (snd _ _) (fst _ _) = lift (snd _ _) (fst _ _) ≫ Δ[1] ◁ A.ι :=
      CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
    rw [show H = lift (snd _ _) (fst _ _) ≫ l from rfl, reassoc_of% e, hl₁, ← Category.assoc,
      comp_lift, lift_snd, lift_fst, lift_fst_snd, Category.id_comp]
  obtain ⟨L, hL, hLb, hLd⟩ := exists_lift_of_homotopy h b H
    (by
      rw [show H = lift (snd _ _) (fst _ _) ≫ l from rfl, Category.assoc, hl₃, ← Category.assoc,
        comp_lift, lift_snd, lift_fst, lift_fst_snd, Category.id_comp])
    (by
      rw [show H = lift (snd _ _) (fst _ _) ≫ l from rfl, ← Category.assoc, comp_lift, ι₁_snd,
        ι₁_fst, hl₂])
    (fun k => by
      let k' : (A : SSet.{u}) _⦋0⦌ := ⟨k, by simp [A, horn_obj_zero]⟩
      have e : lift (SSet.const k) (𝟙 Δ[1]) ≫ H =
          lift (SSet.const (σ.app _ k')) (𝟙 Δ[1]) ≫ homotopy s := by
        rw [show k = A.ι.app _ k' from rfl, ← const_comp, ← lift_whiskerRight_assoc, hH,
          lift_whiskerRight_assoc, const_comp]
      exact (congrArg (fun φ => IsCoCartesianEdge s (SSet.yonedaEquiv φ)) e).mpr
        (TransformationArrows.isCoCartesianEdge_homotopy s _ _))
  refine ⟨⟨⟨L, TransformationArrows.hom_ext ?_ ?_, hLd⟩⟩⟩
  · rw [comp_whiskerRight_assoc]
    exact (congrArg (A.ι ▷ Δ[1] ≫ ·) hL).trans hH
  · rw [Category.assoc]
    refine (congrArg (A.ι ≫ ·) hLb).trans ?_
    exact (sq.w_assoc (selfDomain.toBase q s r)).symm.trans
      (congrArg (σ ≫ ·) (toDomain_toBase h))

end promotedLifts

end InfinityCat
