import Canon.LanglandsStatement.SatakeFunctor.RepresentationFamily
import Canon.Lemmas.InfinityCat.LeftFibrationHom
import Canon.Lemmas.InfinityCat.UniversalMapFactor
import Canon.Lemmas.InfinityCat.PointwiseInvertible
import Canon.Lemmas.LanglandsTheory.Tori.CorrespondenceHomotopy
import Canon.Lemmas.LanglandsTheory.Tori.MappingHomotopy
import Canon.Lemmas.LanglandsTheory.Tori.PostcompAt
import Canon.Lemmas.LanglandsSpectral.HK.Family.RepresentationFibration
import Canon.Lemmas.LanglandsSpectral.TORI.EquivalentOverCalculus

/-!
# A twist by an invertible local system is an equivalence over the operators

If acting by `τ` and then by `τ'` at a point of the de Rham stack of the curve is homotopic over
animated algebras to doing nothing, in both orders, the twists of representations by `τ` and by
`τ'` are inverse up to natural equivalence over the operators of the factorisation operad.  For a
local system of the centre `τ'` is its inverse (Gaitsgory–Raskin, *Proof of the geometric
Langlands conjecture I*, 1.5).

## Main results

* `LanglandsTheory.isEquivalenceOver_twist`: the twist is an equivalence over the operators.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory MonoidalClosed SSet InfinityCat DerivedGeometry LanglandsStatement

noncomputable section

namespace LanglandsTheory

section Cylinder

variable {K X S : SSet.{u}} {q : X ⟶ S}

/-- A homotopy over the base of a left fibration is one along an invertible edge. -/
theorem exists_cylinder [Quasicategory S] (hq : leftFibrations q) (h : K ⊗ Δ[1] ⟶ X)
    (v : K ⟶ S) (hv : h ≫ q = fst _ _ ≫ v) :
    ∃ (J : SSet.{u}) (H : K ⊗ J ⟶ X) (j₀ j₁ : J _⦋0⦌) (ε : Edge j₀ j₁),
      IsInvertibleEdge ε ∧ H ≫ q = fst _ _ ≫ v ∧
        lift (𝟙 K) (SSet.const j₀) ≫ H = ι₀ ≫ h ∧ lift (𝟙 K) (SSet.const j₁) ≫ H = ι₁ ≫ h := by
  have := hq.innerFibration
  have := quasicategory_of_innerFibration q
  obtain ⟨h', h₀, h₁, h'v, hh'⟩ : ∃ h' : K ⊗ Δ[1] ⟶ X, ι₀ ≫ h' = ι₀ ≫ h ∧
      ι₁ ≫ h' = ι₁ ≫ h ∧ h' ≫ q = fst _ _ ≫ v ∧ IsInvertibleTransformation h' := by
    obtain ⟨h', h₀, h₁, h'q, hh'⟩ := (areNaturallyEquivalentOver_of_overHomotopy
      (T := Over.mk v) (Q := Over.mk q) hq h rfl rfl hv).exists_invertibleTransformation
    exact ⟨h', h₀, h₁, h'q.trans (congrArg (fst _ _ ≫ ·)
      (((Category.assoc _ _ _).trans (congrArg (ι₀ ≫ ·) hv)).trans (ι₀_fst_assoc _ _))), hh'⟩
  let s : ((ihom K).obj S) _⦋0⦌ := yonedaEquiv (curry (fst K Δ[0] ≫ v))
  let e₀ := SSet.yonedaEquiv (curry h')
  have hs : ((ihom K).map q).app _ e₀ = ((ihom K).obj S).σ 0 s := by
    change _ = ((ihom K).obj S).map (SimplexCategory.σ 0).op _
    rw [← SSet.yonedaEquiv_comp, ← curry_natural_right, h'v, SSet.yonedaEquiv_naturality,
      ← curry_natural_left]
    refine congrArg (fun f => SSet.yonedaEquiv (curry f)) ?_
    simp
  obtain ⟨e, he, hei⟩ := exists_invertible_fibre_edge (q := (ihom K).map q)
    ((isInvertibleEdge_iff_edge (Edge.mk' e₀)).2 hh'.isInvertibleEdge_curry) hs
  let J : SSet.{u} := fibre ((ihom K).map q) s
  let H : K ⊗ J ⟶ X := K ◁ (fibre ((ihom K).map q) s).ι ≫ (ihom.ev K).app X
  let c : (Δ[1] : SSet.{u}) ⟶ J := SSet.yonedaEquiv.symm e
  have hc : c ≫ (fibre ((ihom K).map q) s).ι = curry h' := by
    refine SSet.yonedaEquiv.injective ((SSet.yonedaEquiv_comp _ _).trans ?_)
    rw [Equiv.apply_symm_apply]
    exact he
  have hcH : K ◁ c ≫ H = h' := by
    rw [← whiskerLeft_comp_assoc, hc, ← uncurry_eq, uncurry_curry]
  have hend : ∀ i : Fin 2, lift (𝟙 K) (SSet.const (c.app _ (stdSimplex.obj₀Equiv.symm i))) ≫ H =
      lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ h' := fun i => by
    have : lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ K ◁ c =
        lift (𝟙 K) (SSet.const (c.app _ (stdSimplex.obj₀Equiv.symm i))) := by
      rw [lift_whiskerLeft, SSet.const_comp]
    rw [← hcH, reassoc_of% this]
  have hsrc : J.δ 1 e = c.app _ (stdSimplex.obj₀Equiv.symm 0) := by
    refine congrArg (fun φ : ⦋0⦌ ⟶ ⦋1⦌ => J.map φ.op e) ?_
    ext a
    fin_cases a
    rfl
  have htgt : J.δ 0 e = c.app _ (stdSimplex.obj₀Equiv.symm 1) := by
    refine congrArg (fun φ : ⦋0⦌ ⟶ ⦋1⦌ => J.map φ.op e) ?_
    ext a
    fin_cases a
    rfl
  refine ⟨J, H, _, _, Edge.mk' e, hei, ?_, ?_, ?_⟩
  · have hι : (fibre ((ihom K).map q) s).ι ≫ (ihom K).map q = SSet.const s := fibre_ι_comp _ _
    rw [Category.assoc, ← ihom.ev_naturality K q, ← whiskerLeft_comp_assoc, hι]
    have hk : (SSet.const s : J ⟶ (ihom K).obj S) =
        SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ curry (fst K Δ[0] ≫ v) := by
      rw [SSet.const_comp]
      refine congrArg SSet.const ?_
      exact (SSet.yonedaEquiv_comp _ _).trans rfl
    rw [hk, whiskerLeft_comp_assoc, ← uncurry_eq, uncurry_curry, whiskerLeft_fst_assoc]
  · exact (congrArg (fun j => lift (𝟙 K) (SSet.const j) ≫ H) hsrc).trans ((hend 0).trans h₀)
  · exact (congrArg (fun j => lift (𝟙 K) (SSet.const j) ≫ H) htgt).trans ((hend 1).trans h₁)

end Cylinder

section Twist

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W V : Prestack k}
  (m : Over.mk (pullback.fst W.proj V.proj ≫ W.proj) ⟶ W.obj) (τ τ' : schemeDeRham X ⟶ V)

/-- A point of `W` acted on by the value of `τ` at a point of the de Rham stack of the curve over
the same algebra. -/
def actAt : pullback W.proj (schemeDeRham X).proj ⟶ W.points :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ Prestack.Hom.points τ)
    (by rw [Category.assoc, Prestack.Hom.points_proj, pullback.condition]) ≫ m.left

/-- Acting keeps the algebra. -/
theorem actAt_proj : actAt m τ ≫ W.proj = pullback.fst _ _ ≫ W.proj :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w m)).trans
    (pullback.lift_fst_assoc _ _ _ _))

/-- The point acted on, with the point of the curve. -/
def actPoint : pullback W.proj (schemeDeRham X).proj ⟶ pullback W.proj (schemeDeRham X).proj :=
  pullback.lift (actAt m τ) (pullback.snd _ _) (by rw [actAt_proj, pullback.condition])

/-- The point of `W` and the point of the curve under a point over the incidences. -/
def pointUnder :
    pullback ((Over.pullback (operationTuples.toAlgebras X)).obj W.obj).hom
        (operationIncidence X).hom ⟶ pullback W.proj (schemeDeRham X).proj :=
  pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _)
    (pullback.snd _ _ ≫ operationIncidencePoint X) (by
      rw [Category.assoc, Category.assoc, operationIncidencePoint_proj]
      exact (congrArg (_ ≫ ·) pullback.condition).trans (pullback.condition_assoc _))

/-- The move of a twist, from acting. -/
theorem twistAt_left :
    (twistAt X m τ (operationTuples.toAlgebras X) (operationIncidence X)
        (operationIncidencePoint X) (operationIncidencePoint_proj X)).left ≫ pullback.fst _ _ =
      pointUnder ≫ actAt m τ := by
  refine (pullback.lift_fst _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _))
  refine congrArg (· ≫ m.left) (pullback.hom_ext ?_ ?_)
  · refine (pullback.lift_fst _ _ _).trans ?_
    exact ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
      (pullback.lift_fst _ _ _))).symm
  · refine (pullback.lift_snd _ _ _).trans ?_
    refine ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Prestack.Hom.points τ)
        (pullback.lift_snd _ _ _)).trans (Category.assoc _ _ _))))).symm

/-- A homotopy from doing nothing to acting by `τ` and then by `τ'` gives an equivalence over the
operators from the identity to twisting by `τ'` and then by `τ`. -/
theorem areNaturallyEquivalentOver_twist_comp [CharZero k]
    (K : pullback W.proj (schemeDeRham X).proj ⊗ Δ[1] ⟶ W.points)
    (hK : K ≫ W.proj = fst _ _ ≫ pullback.fst _ _ ≫ W.proj)
    (hK₀ : SSet.ι₀ ≫ K = pullback.fst _ _) (hK₁ : SSet.ι₁ ≫ K = actPoint m τ ≫ actAt m τ') :
    AreNaturallyEquivalentOver (representationFamily.proj X W) (𝟙 _)
      (representationFamily.twist X m τ' ≫ representationFamily.twist X m τ) := by
  have := animatedAlgebras.quasicategory k
  have := (LanglandsSpectral.isCoCartesianFibration_representationFamily X W).1
  obtain ⟨J, H, j₀, j₁, ε, hε, hHq, H₀, H₁⟩ := exists_cylinder W.property K _ hK
  let N := operationIncidence X
  let Wq := (Over.pullback (operationTuples.toAlgebras X)).obj W.obj
  let g := fun σ => twistAt X m σ (operationTuples.toAlgebras X) N (operationIncidencePoint X)
    (operationIncidencePoint_proj X)
  let P := pullback Wq.hom N.hom
  let hW : P ⊗ J ⟶ Wq.left := pullback.lift (pointUnder ▷ J ≫ H) (fst _ _ ≫ pullback.fst _ _ ≫ Wq.hom)
    (by
      refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hHq).trans ?_)
      rw [whiskerRight_fst_assoc, Category.assoc]
      refine congrArg (fst _ _ ≫ ·) ?_
      rw [pointUnder, pullback.lift_fst_assoc, Category.assoc, Category.assoc]
      exact congrArg (_ ≫ ·) pullback.condition)
  have hWh : hW ≫ Wq.hom = fst _ _ ≫ pullback.fst _ _ ≫ Wq.hom := pullback.lift_snd _ _ _
  have hWj : ∀ (j : J _⦋0⦌), lift (𝟙 P) (SSet.const j) ≫ hW =
      pullback.lift (pointUnder ≫ lift (𝟙 _) (SSet.const j) ≫ H) (pullback.fst _ _ ≫ Wq.hom)
        (by
          rw [Category.assoc, Category.assoc, hHq, lift_fst_assoc, Category.id_comp, pointUnder,
            pullback.lift_fst_assoc, Category.assoc]
          exact congrArg (_ ≫ ·) pullback.condition |>.trans (Category.assoc _ _ _).symm) :=
    fun j => by
      refine pullback.hom_ext ?_ ?_
      · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
          (Eq.trans ?_ (pullback.lift_fst _ _ _).symm))
        rw [← Category.assoc, ← Category.assoc]
        refine congrArg (· ≫ H) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
        · simp
        · simp [SSet.comp_const]
      · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
          (Eq.trans ?_ (pullback.lift_snd _ _ _).symm))
        exact (lift_fst_assoc _ _ _).trans (Category.id_comp _)
  have e₀ : lift (𝟙 _) (SSet.const j₀) ≫ postcompCylinder hW hWh =
      𝟙 (representationPoints X W).left := by
    refine (lift_postcompCylinder hW hWh j₀
      (Over.homMk (U := Over.mk (pullback.fst Wq.hom N.hom ≫ Wq.hom)) (V := Wq)
        (pullback.fst _ _) rfl) ?_).trans (congrArg CommaMorphism.left postcompAt_fst)
    rw [hWj]
    refine pullback.hom_ext ?_ ?_
    · rw [pullback.lift_fst, H₀, hK₀]
      exact pullback.lift_fst _ _ _
    · exact pullback.lift_snd _ _ _
  have e₁ : lift (𝟙 _) (SSet.const j₁) ≫ postcompCylinder hW hWh =
      (representationTwist X m τ).left ≫ (representationTwist X m τ').left := by
    refine (lift_postcompCylinder hW hWh j₁ (moveWithPoint (g τ) ≫ g τ') ?_).trans
      (congrArg CommaMorphism.left (postcompAt_comp (g τ) (g τ'))).symm
    rw [hWj]
    refine pullback.hom_ext ?_ ?_
    · rw [pullback.lift_fst, H₁, hK₁]
      refine Eq.trans ?_ ((Category.assoc _ _ _).trans
        (congrArg (_ ≫ ·) (twistAt_left m τ'))).symm
      rw [← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ actAt m τ') (pullback.hom_ext ?_ ?_)
      · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)
        refine ((twistAt_left m τ).symm.trans ?_)
        refine ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans ?_)).symm
        exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (pullback.lift_fst _ _ _)))
      · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)
        refine (pullback.lift_snd _ _ _).trans ?_
        refine ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans ?_)).symm
        exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (pullback.lift_snd _ _ _)))
    · exact (pullback.lift_snd _ _ _).trans (Over.w (moveWithPoint (g τ) ≫ g τ')).symm
  let ω := representationPoints.toOperation X W
  let a := representationPoints.toAlgebras X W
  let C : (representationPoints X W).left ⊗ J ⟶ (representationPoints X W).left :=
    postcompCylinder hW hWh
  have hC : C ≫ (representationPoints X W).hom = fst _ _ ≫ (representationPoints X W).hom :=
    postcompCylinder_hom hW hWh
  have hCa : C ≫ a = fst _ _ ≫ a :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ operationTuples.toAlgebras X) hC).trans
      (Category.assoc _ _ _))
  have hCω : C ≫ ω = fst _ _ ≫ ω :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (operationTuples X).hom ≫ fst _ _) hC).trans (Category.assoc _ _ _))
  let D := dgPointsOver a
  let hd : D ⊗ J ⟶ D := pullback.lift (pullback.fst a (toAnimated k) ▷ J ≫ C)
    (fst _ _ ≫ pullback.snd _ _)
    (by rw [Category.assoc, hCa, whiskerRight_fst_assoc, Category.assoc, pullback.condition])
  have hdω : hd ≫ pullback.fst a (toAnimated k) ≫ ω = fst _ _ ≫ pullback.fst _ _ ≫ ω :=
    (pullback.lift_fst_assoc _ _ _ _).trans
      (by rw [Category.assoc, hCω, whiskerRight_fst_assoc])
  have hdβ : hd ≫ pullback.snd a (toAnimated k) = fst _ _ ≫ pullback.snd _ _ :=
    pullback.lift_snd _ _ _
  have hdj : ∀ (j : J _⦋0⦌) (c : (representationPoints X W).left ⟶ (representationPoints X W).left)
      (hc : lift (𝟙 _) (SSet.const j) ≫ C = c) (G : D ⟶ D),
      G ≫ pullback.fst a (toAnimated k) = pullback.fst _ _ ≫ c →
      G ≫ pullback.snd a (toAnimated k) = pullback.snd _ _ →
      lift (𝟙 D) (SSet.const j) ≫ hd = G := by
    intro j c hc G h₁ h₂
    refine pullback.hom_ext ?_ ?_
    · rw [h₁, Category.assoc, pullback.lift_fst, ← hc, ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ C) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
      · simp
      · simp [SSet.comp_const]
    · rw [h₂, Category.assoc, hdβ, lift_fst_assoc, Category.id_comp]
  have : SSet.InnerFibration (correspondenceFamily.proj (pullback.fst a (toAnimated k) ≫ ω)
      (pullback.snd a (toAnimated k)) (moduleFamilyProj k)) :=
    ‹SSet.InnerFibration (representationFamily.proj X W)›
  let G := fun σ => dgPointsOverMap (representationTwist X m σ).left
    (show (representationTwist X m σ).left ≫ a = a from
      (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Over.w (representationTwist X m σ))))
  have hGω : ∀ σ, G σ ≫ pullback.fst a (toAnimated k) ≫ ω = pullback.fst _ _ ≫ ω := fun σ => by
    refine (pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans ?_)
    exact congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ _) (Over.w (representationTwist X m σ))))
  have hGβ : ∀ σ, G σ ≫ pullback.snd a (toAnimated k) = pullback.snd _ _ := fun σ =>
    pullback.lift_snd _ _ _
  have h := areNaturallyEquivalentOver_pullback (moduleFamilyProj k) hd hdω hdβ ε hε
    (g₀ := 𝟙 D) (g₁ := G τ ≫ G τ')
    (hdj j₀ _ e₀ _ ((Category.id_comp _).trans (Category.comp_id _).symm) (Category.id_comp _))
    (hdj j₁ _ e₁ _
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ (representationTwist X m τ').left)
          (pullback.lift_fst _ _ _)).trans (Category.assoc _ _ _)))))
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
        (pullback.lift_snd _ _ _))))
    (Category.id_comp _) (Category.id_comp _)
    (by rw [Category.assoc, hGω, hGω]) (by rw [Category.assoc, hGβ, hGβ])
  rw [correspondencePullback_id] at h
  have e := correspondencePullback_comp (moduleFamilyProj k) (G τ') (G τ) (hGω τ') (hGβ τ')
    (hGω τ) (hGβ τ)
  rw [← e] at h
  exact h

/-- **A twist is an equivalence over the operators** when acting by `τ` and then by `τ'`, and the
other way round, is homotopic over animated algebras to doing nothing. -/
theorem isEquivalenceOver_twist [CharZero k]
    (h : ∀ p ∈ [(τ, τ'), (τ', τ)],
      ∃ K : pullback W.proj (schemeDeRham X).proj ⊗ Δ[1] ⟶ W.points,
        K ≫ W.proj = fst _ _ ≫ pullback.fst _ _ ≫ W.proj ∧ SSet.ι₀ ≫ K = pullback.fst _ _ ∧
          SSet.ι₁ ≫ K = actPoint m p.1 ≫ actAt m p.2) :
    IsEquivalenceOver (representationFamily.proj X W) (representationFamily.proj X W)
      (representationFamily.twist X m τ) := by
  obtain ⟨K, hK, hK₀, hK₁⟩ := h (τ', τ) (by simp)
  obtain ⟨K', hK', hK'₀, hK'₁⟩ := h (τ, τ') (by simp)
  have hF := LanglandsSpectral.isCoCartesianFibration_representationFamily X W
  have := hF.1
  have := quasicategory_of_innerFibration (representationFamily.proj X W)
  exact ⟨representationFamily.twist_proj X m τ, representationFamily.twist X m τ',
    representationFamily.twist_proj X m τ',
    areNaturallyEquivalentOver_twist_comp m τ' τ K hK hK₀ hK₁,
    LanglandsSpectral.areNaturallyEquivalentOver_symm
      (areNaturallyEquivalentOver_twist_comp m τ τ' K' hK' hK'₀ hK'₁)⟩

end Twist

end LanglandsTheory

end
