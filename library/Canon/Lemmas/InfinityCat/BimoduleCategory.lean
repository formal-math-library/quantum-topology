import Canon.InfinityCat.BimoduleCategory
import Canon.Lemmas.HigherCat.UpleSubspace
import Canon.Lemmas.InfinityCat.SymmetricMonoidal

/-!
# Lemmas on bimodule categories

The vertices of a bimodule category are the algebras over the simplices of the interval with
the given restrictions to the two ends, and bimodule categories are quasicategories.

## Main results

* `InfinityCat.preEnds_hom_ext`: maps into a simplicial set of maps out of the union of the
  images of two maps are determined by their restrictions along the two maps.
* `InfinityCat.quasicategory_fibre_inf_fibre_pre`: the simplices of maps over a given map to the
  base with given restrictions along two maps form a quasicategory.
* `InfinityCat.SymmetricMonoidalInfinityCategory.homVertexEquiv_mem_bimoduleCategory_iff`: the
  objects of a bimodule category.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits Opposite

namespace InfinityCat

variable {O Z C N K : SSet.{u}}

/-- The inclusion into the union of the images of `a` and `b` of the first of them. -/
def toUnionLeft (a b : Z ⟶ O) : Z ⟶ (Subcomplex.range a ⊔ Subcomplex.range b : O.Subcomplex) :=
  Subcomplex.lift a le_sup_left

/-- The inclusion into the union of the images of `a` and `b` of the second of them. -/
def toUnionRight (a b : Z ⟶ O) : Z ⟶ (Subcomplex.range a ⊔ Subcomplex.range b : O.Subcomplex) :=
  Subcomplex.lift b le_sup_right

/-- Two maps into the simplicial set of maps out of the union of the images of `a` and `b` are
equal if their restrictions along `a` and along `b` are. -/
theorem preEnds_hom_ext (a b : Z ⟶ O)
    {g h : K ⟶ (ihom (Subcomplex.range a ⊔ Subcomplex.range b : O.Subcomplex).toSSet).obj C}
    (ha : g ≫ (MonoidalClosed.pre (toUnionLeft a b)).app C =
      h ≫ (MonoidalClosed.pre (toUnionLeft a b)).app C)
    (hb : g ≫ (MonoidalClosed.pre (toUnionRight a b)).app C =
      h ≫ (MonoidalClosed.pre (toUnionRight a b)).app C) : g = h := by
  have ha' := congrArg MonoidalClosed.uncurry ha
  have hb' := congrArg MonoidalClosed.uncurry hb
  rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_pre_app] at ha' hb'
  refine MonoidalClosed.uncurry_injective ?_
  ext Δ ⟨⟨x, hx⟩, k⟩
  rcases hx with ⟨z, rfl⟩ | ⟨z, rfl⟩
  · exact congrFun (congrArg (fun φ => φ.app Δ) ha') (z, k)
  · exact congrFun (congrArg (fun φ => φ.app Δ) hb') (z, k)

/-- The simplices of the simplicial set of maps from `O` to `C` that lie over a given vertex
`π` and have given restrictions along `a` and `b` form a quasicategory if `q` is an inner
fibration. -/
theorem quasicategory_fibre_inf_fibre_pre (a b : Z ⟶ O) (q : C ⟶ N) [InnerFibration q]
    (π : ((ihom O).obj N) _⦋0⦌) (x y : ((ihom Z).obj C) _⦋0⦌) :
    Quasicategory ((fibre ((ihom O).map q) π ⊓ fibre ((MonoidalClosed.pre a).app C) x ⊓
      fibre ((MonoidalClosed.pre b).app C) y : ((ihom O).obj C).Subcomplex) : SSet.{u}) where
  hornFilling' n i σ₀ h0 hn := by
    let W : ((ihom O).obj C).Subcomplex := fibre ((ihom O).map q) π ⊓
      fibre ((MonoidalClosed.pre a).app C) x ⊓ fibre ((MonoidalClosed.pre b).app C) y
    let U : O.Subcomplex := Subcomplex.range a ⊔ Subcomplex.range b
    let sq₁₃ := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom U.ι q
    let P : SSet.{u} := sq₁₃.pt
    let π' : (ihom O).obj C ⟶ P := sq₁₃.π
    let f₁ : P ⟶ (ihom U.toSSet).obj C := sq₁₃.fst
    let f₂ : P ⟶ (ihom O).obj N := sq₁₃.snd
    have π_fst : π' ≫ f₁ = (MonoidalClosed.pre U.ι).app C := sq₁₃.π_fst
    have π_snd : π' ≫ f₂ = (ihom O).map q := sq₁₃.π_snd
    have : InnerFibration π' := innerFibration_pullbackObjObjπ sq₁₃
    have hlift : HasLiftingProperty Λ[n + 2, i].ι π' :=
      (mem_innerFibrations π') _ (innerHornInclusions.intro i h0 hn)
    have hq : W.ι ≫ (ihom O).map q = const π := by
      rw [← Subcomplex.homOfLE_ι (inf_le_left.trans inf_le_left : W ≤ _), Category.assoc,
        fibre_ι_comp]
      rfl
    have hx : W.ι ≫ (MonoidalClosed.pre a).app C = const x := by
      rw [← Subcomplex.homOfLE_ι (inf_le_left.trans inf_le_right : W ≤ _), Category.assoc,
        fibre_ι_comp]
      rfl
    have hy : W.ι ≫ (MonoidalClosed.pre b).app C = const y := by
      rw [← Subcomplex.homOfLE_ι (inf_le_right : W ≤ _), Category.assoc, fibre_ι_comp]
      rfl
    have hmem : stdSimplex.obj₀Equiv.symm 0 ∈ (Λ[n + 2, i] : (Δ[n + 2] : SSet.{u}).Subcomplex).obj
        (op ⦋0⦌) := by
      rw [SSet.horn_obj_zero]; trivial
    let w : (W : SSet.{u}) _⦋0⦌ := σ₀.app _ ⟨_, hmem⟩
    let v : P _⦋0⦌ := (W.ι ≫ π').app _ w
    have hpa : π' ≫ f₁ ≫ (MonoidalClosed.pre (toUnionLeft a b)).app C =
        (MonoidalClosed.pre a).app C := by
      rw [← Category.assoc, π_fst]
      exact (congrArg (fun φ => φ.app C) (MonoidalClosed.pre_map (toUnionLeft a b) U.ι)).symm
    have hpb : π' ≫ f₁ ≫ (MonoidalClosed.pre (toUnionRight a b)).app C =
        (MonoidalClosed.pre b).app C := by
      rw [← Category.assoc, π_fst]
      exact (congrArg (fun φ => φ.app C) (MonoidalClosed.pre_map (toUnionRight a b) U.ι)).symm
    have hval : ∀ {T : SSet.{u}} (r : (ihom O).obj C ⟶ T) (t : T _⦋0⦌) (s : P ⟶ T),
        π' ≫ s = r → W.ι ≫ r = const t → s.app _ v = t := fun r t s hs ht =>
      (congrArg (fun φ => (W.ι ≫ φ).app _ w) hs).trans
        ((congrArg (fun φ => φ.app _ w) ht).trans (by simp))
    have hconst : W.ι ≫ π' = const v := by
      refine sq₁₃.isPullback.hom_ext ?_ ?_
      · change (W.ι ≫ π') ≫ f₁ = const v ≫ f₁
        refine preEnds_hom_ext a b ?_ ?_
        · rw [Category.assoc, Category.assoc, Category.assoc, hpa, hx, const_comp,
            hval _ _ _ hpa hx]
        · rw [Category.assoc, Category.assoc, Category.assoc, hpb, hy, const_comp,
            hval _ _ _ hpb hy]
      · change (W.ι ≫ π') ≫ f₂ = const v ≫ f₂
        rw [Category.assoc, π_snd, hq, const_comp, hval _ _ _ π_snd hq]
    have sq : CommSq (σ₀ ≫ W.ι) Λ[n + 2, i].ι π' (const v) :=
      ⟨(Category.assoc _ _ _).trans ((congrArg (σ₀ ≫ ·) hconst).trans rfl)⟩
    have key : ∀ {T : SSet.{u}} (r : (ihom O).obj C ⟶ T) (t : T _⦋0⦌) (s : P ⟶ T),
        π' ≫ s = r → W.ι ≫ r = const t → Subcomplex.range sq.lift ≤ fibre r t := by
      intro T r t s hs ht
      refine range_le_fibre r t _ ?_
      rw [← hs, ← Category.assoc, sq.fac_right, const_comp, hval r t s hs ht]
    have hrange : Subcomplex.range sq.lift ≤ W :=
      le_inf (le_inf (key _ _ f₂ π_snd hq) (key _ _ _ hpa hx)) (key _ _ _ hpb hy)
    refine ⟨Subcomplex.lift sq.lift hrange, (cancel_mono W.ι).1 ?_⟩
    rw [Category.assoc, Subcomplex.lift_ι, sq.fac_left]

namespace NDelta

/-- The two ends of the interval lie over the identity of the base. -/
theorem endpoint_comp_overProj (i : Fin 2) :
    endpoint.{u} i ≫ overProj.{u} (fun _ : Fin 1 => ⦋1⦌) = 𝟙 (NDelta.{u} 1) :=
  rfl

end NDelta

namespace SymmetricMonoidalInfinityCategory

variable (S : SymmetricMonoidalInfinityCategory.{u})

/-- The objects of the category of `A`-`B`-bimodules are the algebras over the simplices of
the interval that restrict to `A` and to `B` at the two ends. -/
theorem homVertexEquiv_mem_bimoduleCategory_iff (A B : S.AssociativeAlgebraObject)
    (M : NDelta.over.{u} (fun _ : Fin 1 => ⦋1⦌) ⟶ S.deltaTotal) :
    homVertexEquiv _ _ M ∈ (S.bimoduleCategory A B).obj (op ⦋0⦌) ↔
      IsDeltaAlg (NDelta.overProj.{u} fun _ : Fin 1 => ⦋1⦌) S.deltaProj M ∧
        NDelta.endpoint.{u} 0 ≫ M = A.1 ∧ NDelta.endpoint.{u} 1 ≫ M = B.1 := by
  have h : ∀ (i : Fin 2) (A : NDelta.{u} 1 ⟶ S.deltaTotal),
      homVertexEquiv _ _ M ∈ (fibre ((MonoidalClosed.pre (NDelta.endpoint.{u} i)).app S.deltaTotal)
        (homVertexEquiv _ _ A)).obj (op ⦋0⦌) ↔ NDelta.endpoint.{u} i ≫ M = A := fun i A =>
    (vertex_mem_fibre_iff _ _ _).trans ((Eq.congr_left (HigherCat.pre_app_homVertexEquiv _ _ M)).trans
      (homVertexEquiv _ _).apply_eq_iff_eq)
  have hM : homVertexEquiv _ _ M ∈
      (DeltaAlg (NDelta.overProj.{u} fun _ : Fin 1 => ⦋1⦌) S.deltaProj).obj (op ⦋0⦌) ↔
        IsDeltaAlg (NDelta.overProj.{u} fun _ : Fin 1 => ⦋1⦌) S.deltaProj M := by
    refine (and_congr (vertex_mem_fibre_iff _ _ _) (vertex_mem_fullSubcomplex_iff _)).trans ?_
    rw [Set.mem_ofPred_eq, Equiv.symm_apply_apply]
    exact ⟨And.right, fun h => ⟨congrArg (homVertexEquiv _ _) h.1, h⟩⟩
  exact (and_congr (and_congr hM (h 0 A.1)) (h 1 B.1)).trans and_assoc

/-- The category of `A`-`B`-bimodules is a quasicategory, that is, an infinity-category. -/
instance quasicategory_bimoduleCategory (A B : S.AssociativeAlgebraObject) :
    Quasicategory (S.bimoduleCategory A B : SSet.{u}) := by
  have := S.isSymmetricMonoidal
  have : InnerFibration S.deltaProj :=
    ⟨innerFibrations.pullback_snd _ _ (S.isSymmetricMonoidal.isCoCartesianFibration.1.mem)⟩
  let π := homVertexEquiv _ _ (NDelta.overProj.{u} fun _ : Fin 1 => ⦋1⦌)
  have := quasicategory_fibre_inf_fibre_pre (NDelta.endpoint.{u} 0) (NDelta.endpoint.{u} 1)
    S.deltaProj π (homVertexEquiv _ _ A.1) (homVertexEquiv _ _ B.1)
  have e : S.bimoduleCategory A B =
      (fibre ((ihom _).map S.deltaProj) π ⊓
        fibre ((MonoidalClosed.pre (NDelta.endpoint.{u} 0)).app _) (homVertexEquiv _ _ A.1) ⊓
        fibre ((MonoidalClosed.pre (NDelta.endpoint.{u} 1)).app _) (homVertexEquiv _ _ B.1)) ⊓
      fullSubcomplex _ {x | IsDeltaAlg (NDelta.overProj.{u} fun _ : Fin 1 => ⦋1⦌) S.deltaProj
        ((homVertexEquiv _ _).symm x)} := by
    rw [bimoduleCategory, DeltaAlg]
    ac_rfl
  rw [e]
  exact quasicategory_inf_fullSubcomplex _ _

end SymmetricMonoidalInfinityCategory

end InfinityCat
