import Canon.Lemmas.Links3.Proofs.Hyperbolic.ChainStraightening

/-!
# The chain homotopy from the identity to the straightening

The official chain homotopy from the identity to the straightening of the singular chains of a
hyperbolic manifold comes from the geodesic homotopy, on a prism over every simplex. The proof of
the proportionality of the Gromov norm and the volume builds another one by induction, from geodesic
cones. They differ already on points, but they are homotopic, by cones of the same kind.

## Main definitions

* `Published3.Links.StraighteningHomotopy.prismChain`: the official chain homotopy on the chains of
  the upper half-space.
* `Published3.Links.StraighteningHomotopy.coneHomotopy`: the homotopy of the two chain homotopies
  there.

## Main results

* `Published3.Links.StraighteningHomotopy.exists_straightenChainHomotopy_eq`: they are homotopic.
* `Published3.Links.StraighteningHomotopy.straightenChainHomotopy_ne`: they are not equal.
-/

open CategoryTheory Finsupp Hyperbolic Manifold3.Straighten
open SingularSubdivision hiding chainEquiv chainEquiv_single
open Published3.Links.StraightSimplices (toSheet sheetMap toSheet_straightPoint)
open Published3.Links.Kuhn (chainEquiv)
open Published3.Links.ChainStraightening

noncomputable section

namespace Published3.Links.StraighteningHomotopy

variable {n : ℕ}

/-- The ends of the prism at which the vertices of its `i`-th simplex lie. -/
def level (i : Fin (n + 1)) (j : Fin (n + 2)) : Fin 2 := if j ≤ i.castSucc then 0 else 1

/-- A simplex of the prism of the geodesic homotopy from a singular simplex of the upper half-space
to its straightening. -/
def prismSimplex (i : Fin (n + 1)) (σ : C(Splx n, Hyperbolic.UpperHalfSpace)) :
    C(Splx (n + 1), Hyperbolic.UpperHalfSpace) where
  toFun t := straightPoint ![σ (stdSimplex.map i.predAbove t),
    straighten σ (stdSimplex.map i.predAbove t)] (stdSimplex.map (level i) t)
  continuous_toFun := by
    have h := stdSimplex.continuous_map (S := ℝ) (i.predAbove : Fin (n + 2) → Fin (n + 1))
    have h1 : Continuous fun t : Splx (n + 1) => (![σ (stdSimplex.map i.predAbove t),
        straighten σ (stdSimplex.map i.predAbove t)] : Fin 2 → Hyperbolic.UpperHalfSpace) :=
      continuous_pi (Fin.forall_fin_two.2
        ⟨σ.continuous.comp h, (straighten σ).continuous.comp h⟩)
    simpa only [Function.comp_def] using (continuous_straightPoint (ι := Fin 2)).comp
      (h1.prodMk (stdSimplex.continuous_map (level i)))

/-- The chain of the prism. -/
def prismChain (n : ℕ) : SChain Hyperbolic.UpperHalfSpace n →ₗ[ℤ]
    SChain Hyperbolic.UpperHalfSpace (n + 1) :=
  ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • lmapDomain ℤ ℤ (prismSimplex i)

/-- The chain of the prism of one simplex. -/
theorem prismChain_single (σ : C(Splx n, Hyperbolic.UpperHalfSpace)) :
    prismChain n (single σ 1) =
      ∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • single (prismSimplex i σ) 1 := by
  simp [prismChain, LinearMap.sum_apply, lmapDomain_apply, mapDomain_single]

/-- The chain of the prism commutes with isometries. -/
theorem push_prismChain (g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)
    (c : SChain Hyperbolic.UpperHalfSpace n) :
    push (isometryMap g) (n + 1) (prismChain n c) = prismChain n (push (isometryMap g) n c) := by
  suffices h : push (isometryMap g) (n + 1) ∘ₗ prismChain n =
      prismChain n ∘ₗ push (isometryMap g) n from LinearMap.congr_fun h c
  refine schain_hom_ext fun σ => ?_
  simp only [LinearMap.comp_apply, prismChain_single, push_single, map_sum, map_smul]
  refine Finset.sum_congr rfl fun i _ => congrArg (fun τ => (-1 : ℤ) ^ (i : ℕ) • single τ 1) ?_
  refine ContinuousMap.ext fun t => (straightPoint_isometryEquiv g _ _).symm.trans ?_
  refine congrArg (straightPoint · _) (funext (Fin.forall_fin_two.2 ⟨rfl, ?_⟩))
  exact DFunLike.congr_fun (comp_straighten g σ) _

universe u

variable {X : Type u} [TopologicalSpace X]

/-- The maps of the official prism over a singular simplex with a lift to the upper half-space. -/
theorem homotopy_h_apply (U : Hyperboloid.Uniformization 3 (TopCat.of X))
    {τ : (TopCat.toSSet.obj (TopCat.of X)).obj (.op (.mk n))}
    {σ : C(Splx n, Hyperbolic.UpperHalfSpace)}
    (h : ∀ t, U.cover (sheetMap (σ t)) = (TopCat.of X).toSSetObjEquiv _ τ t) (i : Fin (n + 1))
    (t : Splx (n + 1)) : (TopCat.of X).toSSetObjEquiv _
      ((Published3.Hyperbolic.straightenHomotopy U).toSimplicialObjectHomotopy.h i τ) t =
        U.cover (sheetMap (prismSimplex i σ t)) := by
  have hl : (SSet.stdSimplex.objEquiv (SSet.stdSimplex.objMk₁.{u} i.succ.castSucc)).toOrderHom =
      level i := funext fun j =>
    if_congr (Fin.castSucc_lt_castSucc_iff.trans Fin.le_castSucc_iff.symm) rfl rfl
  have hρ := (Published3.Hyperbolic.exists_lift U ((TopCat.of X).toSSetObjEquiv _
    ((TopCat.toSSet.obj (TopCat.of X)).σ i τ))).choose_spec
  have h1 : (TopCat.of X).toSSetObjEquiv _
      ((Published3.Hyperbolic.straightenHomotopy U).toSimplicialObjectHomotopy.h i τ) =
        U.cover.comp (Published3.Hyperbolic.straightenTrack _ (SSet.stdSimplex.objEquiv
          (SSet.stdSimplex.objMk₁.{u} i.succ.castSucc)).toOrderHom) := rfl
  rw [h1, hl, ContinuousMap.comp_apply, Published3.Hyperbolic.straightenTrack_apply]
  refine (Published3.Hyperbolic.cover_segment_eq U (i.predAbove : Fin (n + 2) → Fin (n + 1))
    (σ := sheetMap.comp σ) (fun t => (hρ t).trans (h _).symm) t _).trans (congrArg U.cover ?_)
  refine Eq.trans ?_ (toSheet_straightPoint _ _).symm
  refine congrArg (Published3.Hyperbolic.straightSimplex · (stdSimplex.map (level i) t))
    (funext (Fin.forall_fin_two.2 ⟨rfl, ?_⟩))
  exact (DFunLike.congr_fun (StraightSimplices.toSheet_comp_straighten σ) _).symm

/-- The official chain homotopy on a chain that comes from the upper half-space. -/
theorem straightenChainHomotopy_push (U : Hyperboloid.Uniformization 3 (TopCat.of X))
    (c : SChain Hyperbolic.UpperHalfSpace n) :
    ((Published3.Hyperbolic.straightenChainHomotopy U ℤ).hom n (n + 1)).hom
        (chainEquiv X n (push (U.cover.comp sheetMap) n c)) =
      -chainEquiv X (n + 1) (push (U.cover.comp sheetMap) (n + 1) (prismChain n c)) := by
  have h : (Published3.Hyperbolic.straightenChainHomotopy U ℤ).hom n (n + 1) =
      -∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • (TopCat.freeModuleFunctor ℤ).map
        ((Published3.Hyperbolic.straightenHomotopy U).toSimplicialObjectHomotopy.h i) :=
    (zero_add _).trans (SimplicialObject.Homotopy.ToChainHomotopy.hom_eq _ n)
  have h2 (A B : ModuleCat.{u} ℤ) (f : Fin (n + 1) → (A ⟶ B)) (x : A) :
      (-∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • f i).hom x =
        -∑ i : Fin (n + 1), (-1 : ℤ) ^ (i : ℕ) • (f i).hom x := by
    simp
  induction c using Finsupp.induction_linear with
  | zero => simp only [map_zero, neg_zero]
  | add c d hc hd => simp only [map_add, hc, hd, neg_add]
  | single σ a =>
    rw [← smul_single_one]
    rw [map_zsmul, map_zsmul, map_zsmul, map_zsmul, map_zsmul, map_zsmul]
    refine Eq.trans (congrArg (a • ·) ?_) (smul_neg _ _)
    rw [push_single, chainEquiv_single, prismChain_single, h]
    simp only [map_sum, map_zsmul, push_single, chainEquiv_single]
    refine (h2 _ _ _ _).trans (congrArg Neg.neg (Finset.sum_congr rfl fun i _ => ?_))
    refine congrArg ((-1 : ℤ) ^ (i : ℕ) • ·) (Finsupp.mapDomain_single.trans ?_)
    refine congrArg (single · (1 : ℤ)) ?_
    exact ((TopCat.of X).toSSetObjEquiv _).eq_symm_apply.2
      (ContinuousMap.ext (homotopy_h_apply U (fun _ => rfl) i))

/-- The official boundary is the boundary of the proofs. -/
theorem d_chainEquiv (c : SChain X (n + 1)) :
    (((TopCat.singularChainComplexOver ℤ).obj (TopCat.of X)).d (n + 1) n).hom
      (chainEquiv X (n + 1) c) = chainEquiv X n (sbdry X n c) := by
  have h : ((TopCat.singularChainComplexOver ℤ).obj (TopCat.of X)).d (n + 1) n =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • (TopCat.freeModuleFunctor ℤ).map
        ((TopCat.toSSet.obj (TopCat.of X)).δ i) :=
    AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq _ _
  have h2 (A B : ModuleCat.{u} ℤ) (f : Fin (n + 2) → (A ⟶ B)) (x : A) :
      (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • f i).hom x =
        ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • (f i).hom x := by
    simp
  induction c using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add c d hc hd => simp only [map_add, hc, hd]
  | single σ a =>
    rw [← smul_single_one, map_zsmul, map_zsmul, map_zsmul, map_zsmul]
    refine congrArg (a • ·) ?_
    rw [sbdry_single, h, chainEquiv_single]
    simp only [map_sum, map_zsmul, chainEquiv_single]
    refine (h2 _ _ _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
    exact congrArg ((-1 : ℤ) ^ (i : ℕ) • ·) Finsupp.mapDomain_single

/-- Chains of the upper half-space with the same image in the hyperboloid are equal. -/
theorem push_sheetMap_injective : Function.Injective (push sheetMap n) :=
  Finsupp.mapDomain_injective fun _ _ h =>
    ContinuousMap.ext fun t => toSheet.injective (DFunLike.congr_fun h t)

/-- The chain of the prism joins the identity and the straightening. -/
theorem sbdry_prismChain (c : SChain Hyperbolic.UpperHalfSpace (n + 1)) :
    sbdry _ (n + 1) (prismChain (n + 1) c) + prismChain n (sbdry _ n c) =
      straightenChain (n + 1) c - c := by
  let U := Published3.Hyperbolic.identityUniformization 3
  have h := congrArg (fun f => f.hom (chainEquiv (Hyperboloid.sheet 3) (n + 1)
    (push sheetMap (n + 1) c))) ((Published3.Hyperbolic.straightenChainHomotopy U ℤ).comm (n + 1))
  rw [dNext_eq _ (i' := n) rfl, prevD_eq _ (j' := n + 2) rfl] at h
  simp only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
    HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply] at h
  have h1 := straightenChainHomotopy_push U (n := n) (sbdry _ n c)
  have h2 := straightenChainHomotopy_push U c
  have h3 := straightenChain_push U c
  rw [show U.cover.comp sheetMap = sheetMap from rfl] at h1 h2 h3
  rw [d_chainEquiv, ← push_sbdry] at h
  rw [h1, h2, h3, map_neg, d_chainEquiv, ← push_sbdry] at h
  refine push_sheetMap_injective ((chainEquiv _ (n + 1)).injective ?_)
  rw [map_add, map_add, map_sub, map_sub, h]
  abel

/-- The prism of a point is a closed path. -/
theorem sbdry_prismChain_zero (c : SChain Hyperbolic.UpperHalfSpace 0) :
    sbdry _ 0 (prismChain 0 c) = 0 := by
  let U := Published3.Hyperbolic.identityUniformization 3
  have h0 := (Published3.Hyperbolic.straightenChainHomotopy U ℤ).comm 0
  rw [dNext_eq_zero _ _ (by simp), zero_add, prevD_eq _ (j' := 1) rfl] at h0
  have h := congrArg (fun f => f.hom (chainEquiv (Hyperboloid.sheet 3) 0 (push sheetMap 0 c))) h0
  simp only [ModuleCat.hom_add, LinearMap.add_apply, ModuleCat.hom_comp, LinearMap.comp_apply,
    HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply] at h
  have h2 := straightenChainHomotopy_push U c
  have h3 := straightenChain_push U c
  rw [show U.cover.comp sheetMap = sheetMap from rfl] at h2 h3
  rw [h2, h3, map_neg, d_chainEquiv, ← push_sbdry, straightenChain_zero, LinearMap.id_apply,
    right_eq_add, neg_eq_zero] at h
  exact push_sheetMap_injective ((chainEquiv _ 0).injective (h.trans (by simp)))

/-- The difference of the two chain homotopies on the chains of the upper half-space. -/
def difference (n : ℕ) : SChain Hyperbolic.UpperHalfSpace n →ₗ[ℤ]
    SChain Hyperbolic.UpperHalfSpace (n + 1) :=
  homotopy n - prismChain n

/-- The difference of the two chain homotopies is a cycle. -/
theorem sbdry_difference (c : SChain Hyperbolic.UpperHalfSpace (n + 1)) :
    sbdry _ (n + 1) (difference (n + 1) c) = -difference n (sbdry _ n c) := by
  have h := (sbdry_homotopy c).trans (sbdry_prismChain c).symm
  rw [difference, difference, LinearMap.sub_apply, LinearMap.sub_apply, map_sub, neg_sub,
    sub_eq_sub_iff_add_eq_add, h]
  exact add_comm _ _

/-- The difference of the two chain homotopies is closed on points. -/
theorem sbdry_difference_zero (c : SChain Hyperbolic.UpperHalfSpace 0) :
    sbdry _ 0 (difference 0 c) = 0 := by
  rw [difference, LinearMap.sub_apply, map_sub, sbdry_prismChain_zero]
  simp [homotopy]

/-- The homotopy between the two chain homotopies: on a simplex the geodesic cone from its first
vertex over what the lower degrees leave. -/
def coneHomotopy : ∀ n, SChain Hyperbolic.UpperHalfSpace n →ₗ[ℤ]
    SChain Hyperbolic.UpperHalfSpace (n + 2)
  | 0 => Finsupp.linearCombination ℤ fun σ : C(Splx 0, Hyperbolic.UpperHalfSpace) =>
      coneChain (σ (stdSimplex.vertex 0)) 1 (difference 0 (single σ 1))
  | n + 1 => Finsupp.linearCombination ℤ fun σ : C(Splx (n + 1), Hyperbolic.UpperHalfSpace) =>
      coneChain (σ (stdSimplex.vertex 0)) (n + 2) (difference (n + 1) (single σ 1) +
        coneHomotopy n (sbdry _ n (single σ 1)))

/-- The cone on a point. -/
theorem coneHomotopy_zero_single (σ : C(Splx 0, Hyperbolic.UpperHalfSpace)) :
    coneHomotopy 0 (single σ 1) =
      coneChain (σ (stdSimplex.vertex 0)) 1 (difference 0 (single σ 1)) := by
  simp [coneHomotopy]

/-- The cone on a simplex of positive degree. -/
theorem coneHomotopy_single (σ : C(Splx (n + 1), Hyperbolic.UpperHalfSpace)) :
    coneHomotopy (n + 1) (single σ 1) = coneChain (σ (stdSimplex.vertex 0)) (n + 2)
      (difference (n + 1) (single σ 1) + coneHomotopy n (sbdry _ n (single σ 1))) := by
  simp [coneHomotopy]

/-- The cones join the two chain homotopies on points. -/
theorem sbdry_coneHomotopy_zero (c : SChain Hyperbolic.UpperHalfSpace 0) :
    sbdry _ 1 (coneHomotopy 0 c) = difference 0 c := by
  suffices h : sbdry Hyperbolic.UpperHalfSpace 1 ∘ₗ coneHomotopy 0 = difference 0 from
    LinearMap.congr_fun h c
  refine schain_hom_ext fun σ => ?_
  rw [LinearMap.comp_apply, coneHomotopy_zero_single, sbdry_coneChain, sbdry_difference_zero,
    map_zero, sub_zero]

/-- The cones join the two chain homotopies. -/
theorem sbdry_coneHomotopy (c : SChain Hyperbolic.UpperHalfSpace (n + 1)) :
    sbdry _ (n + 2) (coneHomotopy (n + 1) c) =
      difference (n + 1) c + coneHomotopy n (sbdry _ n c) := by
  suffices h : sbdry Hyperbolic.UpperHalfSpace (n + 2) ∘ₗ coneHomotopy (n + 1) =
      difference (n + 1) + coneHomotopy n ∘ₗ sbdry _ n from LinearMap.congr_fun h c
  induction n with
  | zero =>
    refine schain_hom_ext fun σ => ?_
    rw [LinearMap.comp_apply, coneHomotopy_single, sbdry_coneChain, map_add, sbdry_difference,
      sbdry_coneHomotopy_zero, neg_add_cancel, map_zero, sub_zero]
    rfl
  | succ n ih =>
    refine schain_hom_ext fun σ => ?_
    rw [LinearMap.comp_apply, coneHomotopy_single, sbdry_coneChain, map_add, sbdry_difference]
    have h := LinearMap.congr_fun (ih (sbdry _ (n + 1) (single σ 1)))
      (sbdry _ (n + 1) (single σ 1))
    rw [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.comp_apply, sbdry_sbdry, map_zero,
      add_zero] at h
    rw [h, neg_add_cancel, map_zero, sub_zero]
    rfl

/-- The difference of the chain homotopies commutes with isometries. -/
theorem push_difference (g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)
    (c : SChain Hyperbolic.UpperHalfSpace n) :
    push (isometryMap g) (n + 1) (difference n c) = difference n (push (isometryMap g) n c) := by
  rw [difference, LinearMap.sub_apply, LinearMap.sub_apply, map_sub, push_homotopy, push_prismChain]

/-- The cones commute with isometries. -/
theorem push_coneHomotopy (g : Hyperbolic.UpperHalfSpace ≃ᵢ Hyperbolic.UpperHalfSpace)
    (c : SChain Hyperbolic.UpperHalfSpace n) :
    push (isometryMap g) (n + 2) (coneHomotopy n c) =
      coneHomotopy n (push (isometryMap g) n c) := by
  suffices h : push (isometryMap g) (n + 2) ∘ₗ coneHomotopy n =
      coneHomotopy n ∘ₗ push (isometryMap g) n from LinearMap.congr_fun h c
  induction n with
  | zero =>
    refine schain_hom_ext fun σ => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, coneHomotopy_zero_single, push_coneChain,
      push_difference, push_single, coneHomotopy_zero_single]
    rfl
  | succ n ih =>
    refine schain_hom_ext fun σ => ?_
    have h := LinearMap.congr_fun (ih (sbdry _ n (single σ 1))) (sbdry _ n (single σ 1))
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at h
    rw [LinearMap.comp_apply, LinearMap.comp_apply, coneHomotopy_single, push_coneChain, map_add,
      push_difference, h, push_sbdry, push_single, coneHomotopy_single]
    rfl

variable (S : CompleteStructure X)

/-- **The chain homotopies.** The official chain homotopy from the identity to the straightening of
the chains of a complete hyperbolic 3-manifold and the one of the proofs, which has the other sign,
are homotopic. -/
theorem exists_straightenChainHomotopy_eq : ∃ Q : ∀ n, SChain X n →ₗ[ℤ] SChain X (n + 2),
    (∀ c, ((Published3.Hyperbolic.straightenChainHomotopy (uniformization S) ℤ).hom 0 1).hom
      (chainEquiv X 0 c) = chainEquiv X 1 (sbdry X 1 (Q 0 c) - homotopyBase S 0 c)) ∧
    ∀ n c, ((Published3.Hyperbolic.straightenChainHomotopy (uniformization S) ℤ).hom
      (n + 1) (n + 2)).hom (chainEquiv X (n + 1) c) = chainEquiv X (n + 2)
        (sbdry X (n + 2) (Q (n + 1) c) - Q n (sbdry X n c) - homotopyBase S (n + 1) c) := by
  have hQ {n} (c : SChain Hyperbolic.UpperHalfSpace n) := descend_push S
    (fun g _ => push_coneHomotopy g) c
  have hH {n} (c : SChain Hyperbolic.UpperHalfSpace n) :=
    straightenChainHomotopy_push (uniformization S) c
  rw [cover_comp_sheetMap] at hH
  refine ⟨fun n => descend S (coneHomotopy n), fun c => ?_, fun n c => ?_⟩
  · obtain ⟨c, rfl⟩ := exists_push_projMap_eq S c
    rw [hH, hQ, homotopyBase_push, ← push_sbdry, sbdry_coneHomotopy_zero, ← map_sub, difference,
      LinearMap.sub_apply, sub_sub_cancel_left, map_neg, map_neg]
  · obtain ⟨c, rfl⟩ := exists_push_projMap_eq S c
    beta_reduce
    rw [hH, hQ, ← push_sbdry, ← push_sbdry, hQ, homotopyBase_push, sbdry_coneHomotopy, ← map_sub,
      ← map_sub, add_sub_cancel_right, difference, LinearMap.sub_apply, sub_sub_cancel_left,
      map_neg, map_neg]

/-- **They are not equal.** On a point the chain homotopy of the proofs is zero, and the official
one is not. -/
theorem straightenChainHomotopy_ne (σ : C(Splx 0, X)) : homotopyBase S 0 (single σ 1) = 0 ∧
    ((Published3.Hyperbolic.straightenChainHomotopy (uniformization S) ℤ).hom 0 1).hom
      (chainEquiv X 0 (single σ 1)) ≠ 0 := by
  refine ⟨by simp [homotopyBase, descend, homotopy], fun h => ?_⟩
  have h1 := straightenChainHomotopy_push (uniformization S) (single (simplexLift S σ) 1)
  rw [cover_comp_sheetMap, push_single, projMap_comp_simplexLift, h, prismChain_single] at h1
  simp [push_single] at h1

end Published3.Links.StraighteningHomotopy
