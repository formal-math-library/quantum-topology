import Canon.Lemmas.InfinityCat.CommutativeModules.Proofs.RestrictionAdjunction
import Canon.Lemmas.InfinityCat.CommutativeModules.SparseFamily
import Canon.Lemmas.InfinityCat.SectionsSmall.CoCartesianSectionClasses
import Canon.Lemmas.InfinityCat.InitialExtension

/-!
# Transport of modules along an invertible map of algebras: the homotopy

Along an invertible edge of commutative algebras the modules move by a homotopy whose values at
all semi-inert maps are invertible: the values of the algebras are given on null maps and extend
with invertible components to all semi-inert maps, as coCartesian homotopies over constant
pointed sets do.  No colimits are needed (Lurie, *Higher algebra*, Theorem 3.4.4.3 needs them for
an arbitrary edge).

## Main results

* `InfinityCat.commutativeModules.HasInvertibleValues`
* `InfinityCat.commutativeModules.exists_transformation_of_invertible`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.commutativeModules

variable {C : SSet.{u}} {q : C ⟶ NFin.{u}}

/-- The values of a homotopy of modules at every semi-inert map out of its pointed set are
invertible. -/
def HasInvertibleValues {K : SSet.{u}} (h : K ⊗ Δ[1] ⟶ commutativeModules q) : Prop :=
  ∀ (k : K _⦋0⦌) (s : semiInertArrows.{u} _⦋0⦌)
    (hs : (lift (SSet.const k) (𝟙 Δ[1]) ≫ h) ≫ toFinPointed q =
      SSet.const s ≫ semiInertArrows.source),
    C.IsInvertibleEdge
      (SSet.yonedaEquiv (valueMap q (lift (SSet.const k) (𝟙 Δ[1]) ≫ h) (SSet.const s) hs))

/-- **The homotopy of modules along an invertible edge of algebras.** -/
theorem exists_transformation_of_invertible [InnerFibration q]
    {A B : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}) _⦋0⦌} (f : Edge A B)
    (hf : (operadAlgebras (𝟙 NFin.{u}) q : SSet.{u}).IsInvertibleEdge f.edge) :
    ∃ φ : (commutativeModulesOver q A : SSet.{u}) ⊗ Δ[1] ⟶ commutativeModules q,
      φ ≫ toAlgebras q = snd _ _ ≫ SSet.yonedaEquiv.symm f.edge ∧
        φ ≫ toFinPointed q = fst _ _ ≫ commutativeModulesOver.proj q A ∧
        ι₀ ≫ φ = (commutativeModulesOver q A).ι ∧ HasInvertibleValues φ := by
  have : Quasicategory C := quasicategory_of_innerFibration q
  let M : SSet.{u} := commutativeModulesOver q A
  let c : M ⟶ NFin.{u} := commutativeModulesOver.proj q A
  let W : SSet.{u} := matchedPairs c semiInertArrows.source
  let ψ : W ⟶ semiInertArrows.{u} := (matchedPairs c semiInertArrows.source).ι ≫ snd _ _
  let x₀ : W ⟶ commutativeModules q :=
    (matchedPairs c semiInertArrows.source).ι ≫ fst _ _ ≫ (commutativeModulesOver q A).ι
  have hψ : x₀ ≫ toFinPointed q = ψ ≫ semiInertArrows.source :=
    SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun z ↦ z.2
  let N : W.Subcomplex := semiInertArrows.null.preimage ψ
  let g : (N : SSet.{u}) ⊗ Δ[1] ⟶ C :=
    lift (snd _ _ ≫ SSet.yonedaEquiv.symm f.edge)
      (fst _ _ ≫ N.ι ≫ ψ ≫ semiInertArrows.target) ≫ algebraEval q
  let v : W ⊗ Δ[1] ⟶ NFin.{u} := fst _ _ ≫ ψ ≫ semiInertArrows.target
  have hgv : g ≫ q = N.ι ▷ Δ[1] ≫ v := by
    rw [Category.assoc, algebraEval_comp, lift_snd, whiskerRight_fst_assoc]
  have hg₀ : ι₀ ≫ g = N.ι ≫ valueMap q x₀ ψ hψ := by
    refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
    refine Eq.trans ?_ (value_of_mem_null _ _ z.2 _).symm
    refine congrArg (fun w ↦ (algebraEval q).app d (w, _)) ?_
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app
      (fibre_ι_comp (toAlgebras q) A) d) z.1.1.1).symm
    exact ConcreteCategory.congr_hom (NatTrans.congr_app
      ((ι₀_snd_yonedaEquiv_symm f.edge).trans (congrArg SSet.const f.src_eq)) d) z
  have hedge : ∀ k : (N : SSet.{u}) _⦋0⦌,
      IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ g)) := fun k ↦ by
    let T : NFin.{u} _⦋0⦌ := (N.ι ≫ ψ ≫ semiInertArrows.target).app _ k
    have e : lift (SSet.const k) (𝟙 Δ[1]) ≫ g =
        SSet.yonedaEquiv.symm f.edge ≫ lift (𝟙 _) (SSet.const T) ≫ algebraEval q := by
      simp only [g, ← Category.assoc]
      congr 1
    rw [e, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact isCoCartesianEdge_of_isInvertibleEdge (inferInstanceAs (InnerFibration q))
      (Edge.mk' _) (LocalizationExistence.isInvertibleEdge_app _ hf)
  have hdeg : ∀ b : W _⦋0⦌, SSet.yonedaEquiv (lift (SSet.const b) (𝟙 Δ[1]) ≫ v) =
      NFin.{u}.σ 0 (q.app _ ((valueMap q x₀ ψ hψ).app _ b)) := fun b ↦ by
    rw [lift_fst_assoc, SSet.const_comp]
    refine (show SSet.yonedaEquiv (SSet.const (X := Δ[1]) _) = NFin.{u}.σ 0 _ from ?_).trans
      (congrArg (NFin.{u}.σ 0) (app_value _ _ _).symm)
    exact congrArg (fun β ↦ NFin.{u}.map β _) (Quiver.Hom.unop_inj (Subsingleton.elim _ _))
  obtain ⟨G, hGN, hG₀, hGv, hGc⟩ := exists_coCartesian_homotopy_extension (p := q) N g
    (valueMap q x₀ ψ hψ) v hg₀ hgv
    (by rw [valueMap_comp, ι₀_fst_assoc]) hedge fun b _ ↦
      ⟨C.σ 0 ((valueMap q x₀ ψ hψ).app _ b), δ_comp_σ_succ_apply (0 : Fin 1) _,
        (σ_naturality_apply q 0 _).trans (hdeg b).symm,
        isCoCartesianEdge_of_isInvertibleEdge (inferInstanceAs (InnerFibration q)) (Edge.id _)
          ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩⟩
  have hGi : ∀ b, Nonempty (Edge.mk' (homotopyTrace G b)).InvStruct := fun b ↦
    (hGc b).invStruct_of_degenerate (s := q.app _ ((valueMap q x₀ ψ hψ).app _ b))
      (by
        rw [← SSet.yonedaEquiv_comp, Category.assoc, hGv]
        exact hdeg b)
  -- the same on the pairs over the cylinder
  let D := matchedPairs (fst M Δ[1] ≫ c) semiInertArrows.source
  let θ : (D : SSet.{u}) ⟶ W ⊗ Δ[1] :=
    lift (Subcomplex.lift (lift (D.ι ≫ fst _ _ ≫ fst _ _) (D.ι ≫ snd _ _))
      (by rintro d _ ⟨z, rfl⟩; exact z.2)) (D.ι ≫ fst _ _ ≫ snd _ _)
  have hH : (θ ≫ G) ≫ q = D.ι ≫ snd _ _ ≫ semiInertArrows.target := by
    rw [Category.assoc, hGv]
    rfl
  have hnull : ∀ d (p : (D : SSet.{u}).obj d), p.1.2 ∈ semiInertArrows.null.obj d →
      (θ ≫ G).app d p = (algebraEval q).app d
        ((snd M Δ[1] ≫ SSet.yonedaEquiv.symm f.edge).app d p.1.1,
          semiInertArrows.target.app d p.1.2) := fun d p hp ↦ by
    let z : W.obj d := ((θ.app d p).1)
    let z' : (N : SSet.{u}).obj d := ⟨z, hp⟩
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hGN d)
      ((z', p.1.1.2) : ((N : SSet.{u}) ⊗ Δ[1]).obj d)
  have hinert : ∀ (t : (M ⊗ Δ[1] : SSet.{u}).obj (op ⦋0⦌)) (p : (D : SSet.{u}).obj (op ⦋1⦌)),
      p.1.1 = (M ⊗ Δ[1] : SSet.{u}).σ 0 t → NFin.IsInertEdge (semiInertArrows.target.app _ p.1.2) →
        IsCoCartesianEdge q ((θ ≫ G).app _ p) := by
    rintro ⟨k, i⟩ p ht hp
    let w : W _⦋1⦌ := (θ.app _ p).1
    have hw : (θ ≫ G).app _ p = G.app _ (w, (Δ[1] : SSet.{u}).σ 0 i) :=
      congrArg (fun t ↦ G.app (op ⦋1⦌) (w, t)) (congrArg Prod.snd ht)
    have h₀ : IsCoCartesianEdge q ((ι₀ ≫ G).app _ w) := by
      rw [hG₀]
      have hk : p.1.1.1 = M.σ 0 k := congrArg Prod.fst ht
      have hx : x₀.app _ w = (commutativeModules q).σ 0 ((commutativeModulesOver q A).ι.app _ k) :=
        (congrArg ((commutativeModulesOver q A).ι.app _) hk).trans (σ_naturality_apply _ 0 k)
      change IsCoCartesianEdge q (value (x₀.app _ w) (ψ.app _ w) _)
      exact (congrArg (IsCoCartesianEdge q) (value_congr hx rfl _)).mpr
        (isCoCartesianEdge_value _ _ hp _)
    rw [hw]
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
    have hj : G.app (op ⦋1⦌) (w, (Δ[1] : SSet.{u}).σ 0 (stdSimplex.obj₀Equiv.symm j)) =
        (lift (𝟙 W) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ G).app _ w :=
      congrArg (fun t ↦ G.app (op ⦋1⦌) (w, t))
        (SSet.stdSimplex.ext _ _ fun l ↦ by fin_cases l <;> rfl)
    rw [hj]
    match j with
    | 0 => exact h₀
    | 1 =>
      exact isCoCartesianEdge_app_of_invertible_homotopy (q := q)
        (inferInstanceAs (InnerFibration q)) hGi h₀
  obtain ⟨φ, hφc, hφa, hφv⟩ := exists_ofPairs (fst M Δ[1] ≫ c)
    (snd M Δ[1] ≫ SSet.yonedaEquiv.symm f.edge) (θ ≫ G) hH hnull hinert
  refine ⟨φ, hφa, hφc, ?_, fun k s hs ↦ ?_⟩
  · refine hom_ext_value ?_ ?_ fun d x s hx hy ↦ ?_
    · rw [Category.assoc, hφc, ι₀_fst_assoc]
      rfl
    · rw [Category.assoc, hφa, ι₀_snd_yonedaEquiv_symm, f.src_eq, fibre_ι_comp]
    · let z : W.obj d := ⟨(x, s), hy⟩
      refine (hφv d _ s hx hy).trans ?_
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hG₀ d) z).trans rfl
  · have hk : c.app _ k = semiInertArrows.source.app _ s := by
      rw [Category.assoc, hφc, lift_fst_assoc, SSet.const_comp, SSet.const_comp] at hs
      have h := congrArg (fun ξ : Δ[1] ⟶ NFin.{u} ↦
        SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ ξ)) hs
      simpa only [comp_const, SSet.yonedaEquiv_const] using h
    let b : W _⦋0⦌ := ⟨(k, s), hk⟩
    have e : valueMap q (lift (SSet.const k) (𝟙 Δ[1]) ≫ φ) (SSet.const s) hs =
        lift (SSet.const b) (𝟙 Δ[1]) ≫ G := by
      refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun w ↦ ?_
      exact (hφv d _ _ _ ((ConcreteCategory.congr_hom (NatTrans.congr_app hφc d) _).symm.trans
        (ConcreteCategory.congr_hom (NatTrans.congr_app hs d) w))).trans rfl
    rw [e]
    obtain ⟨I⟩ := hGi b
    exact ⟨I.ofEq rfl⟩

end InfinityCat.commutativeModules
