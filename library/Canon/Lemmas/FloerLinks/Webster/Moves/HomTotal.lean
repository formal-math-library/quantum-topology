/-
The totalised maps out of a complex of bimodules as cochains.
-/
import Canon.Lemmas.FloerLinks.Webster.Moves.ResolutionFunctors
import Canon.Lemmas.FloerLinks.Webster.Moves.TiltingDetection
import Canon.Lemmas.FloerLinks.Webster.TotalAdjunction

/-!
# The totalised maps out of a complex of bimodules as cochains

Let the elements of the terms of `Φ N` be the maps from the terms of a complex `P` of modules to
`T N`, up to the usual sign of the differential, as for `Φ = Hom_B(W, -)` and the right modules `P`
of a complex `W` of bimodules. An element of degree `i` of the total complex of `Φ Y` is then a
cochain of degree `i` from `P` to `T Y`, compatibly with the differentials and with maps of `Y`. So
if the totalisation of `Φ` sends a map to a quasi-isomorphism, the map induces bijections on the
cohomology of the maps out of `P`.

## Main definitions

* `FloerLinks.Webster.cochainOf`: the cochain of an element.
* `FloerLinks.Webster.rightComplex`: the right modules of a complex of bimodules.
* `FloerLinks.Webster.rightForget`: a left module as a right module, without grading.
* `FloerLinks.Webster.homMapEquiv`: the elements of `Hom_B(W, N)` as maps of right modules.

## Main results

* `FloerLinks.Webster.isHomQuasiIso_of_finTot`
-/

open CategoryTheory Limits MulOpposite ComplexShape HomologicalComplex₂
open CochainComplex.HomComplex

noncomputable section

namespace FloerLinks.Webster

section Cochains

universe w w' v v' u u' r

variable {A : Type u'} [Category.{v'} A] [Preadditive A] {B : Type u} [Category.{v} B]
  [Preadditive B] {S : Type r} [Ring S] (U : A ⥤ ModuleCat.{w'} S)
  {R : Type w} [Ring R] (T : B ⥤ ModuleCat.{w} R) [T.Additive]
  {P : CochainComplex (ModuleCat.{w} R) ℤ} {Φ : B ⥤ CochainComplex A ℤ} [Φ.Additive]
  [HasTotals Φ]
  (E : ∀ (p : ℤ) (N : B), U.obj ((Φ.obj N).X (-p)) ≃+ (P.X p ⟶ T.obj N))
  (hE : ∀ (p : ℤ) {N N' : B} (b : N ⟶ N') (x : U.obj ((Φ.obj N).X (-p))),
    E p N' (U.map ((Φ.map b).f (-p)) x) = E p N x ≫ T.map b)
  (hd : ∀ (p : ℤ) (N : B) (x : U.obj ((Φ.obj N).X (-(p + 1)))),
    E p N (U.map ((Φ.obj N).d (-(p + 1)) (-p)) x) =
      (-p).negOnePow • (P.d p (p + 1) ≫ E (p + 1) N x))
  (Y : CochainComplex B ℤ)

/-- The cochain of an element of the total complex. -/
def cochainOf (i : ℤ) : U.obj (((finTot Φ).obj Y).X i) →+
    Cochain P ((T.mapHomologicalComplex (up ℤ)).obj Y) i :=
  AddMonoidHom.mk' (fun x => Cochain.mk fun p q h => E p (Y.X q)
      (U.map (totalPart ((Φ.mapHomologicalComplex (up ℤ)).obj Y) q (-p) i (by omega)) x))
    fun x y => by
      ext p q h : 1
      exact (congrArg (E p (Y.X q)) (map_add _ x y)).trans (map_add _ _ _)

/-- The component of a cochain of an element. -/
theorem cochainOf_v (i : ℤ) (x : U.obj (((finTot Φ).obj Y).X i)) (p q : ℤ) (h : p + i = q) :
    (cochainOf U T E Y i x).v p q h = E p (Y.X q)
      (U.map (totalPart ((Φ.mapHomologicalComplex (up ℤ)).obj Y) q (-p) i (by omega)) x) :=
  rfl

omit [Preadditive A] in
/-- The value at an element of a composite. -/
theorem map_apply_map_apply {M N K : A} (f : M ⟶ N) (g : N ⟶ K) (x : U.obj M) :
    U.map g (U.map f x) = U.map (f ≫ g) x := by
  rw [U.map_comp, ModuleCat.comp_apply]

include hE in
/-- The cochains of maps of complexes. -/
theorem cochainOf_map {Y' : CochainComplex B ℤ} (g : Y ⟶ Y') (i : ℤ)
    (x : U.obj (((finTot Φ).obj Y).X i)) :
    cochainOf U T E Y' i (U.map (((finTot Φ).map g).f i) x) =
      (cochainOf U T E Y i x).comp
        (Cochain.ofHom ((T.mapHomologicalComplex (up ℤ)).map g)) (add_zero i) := by
  ext p q h : 1
  rw [cochainOf_v, Cochain.comp_zero_cochain_v, cochainOf_v, Cochain.ofHom_v]
  refine Eq.trans (congrArg (E p (Y'.X q)) ?_) (hE p (g.f q) _)
  exact (map_apply_map_apply U _ _ x).trans ((congrArg (fun f => U.map f x)
    (map_totalPart ((Φ.mapHomologicalComplex (up ℤ)).map g) q (-p) i (by omega))).trans
      (map_apply_map_apply U _ _ x).symm)

variable [U.Additive]

/-- The value at an element of the maps out of an object. -/
def mapEval {M N : A} (x : U.obj M) : (M ⟶ N) →+ U.obj N :=
  AddMonoidHom.mk' (fun f => U.map f x) fun f g => by
    rw [U.map_add]
    rfl

/-- The identity keeps the elements. -/
theorem mapEval_id {M : A} (x : U.obj M) : mapEval U x (𝟙 M) = x := by
  show U.map (𝟙 M) x = x
  rw [U.map_id, ModuleCat.id_apply]

include hE hd in
/-- The cochain of the differential. -/
theorem δ_cochainOf (i j : ℤ) (hij : i + 1 = j) (x : U.obj (((finTot Φ).obj Y).X i)) :
    δ i j (cochainOf U T E Y i x) =
      cochainOf U T E Y j (U.map (((finTot Φ).obj Y).d i j) x) := by
  ext p q h : 1
  rw [δ_v i j hij _ p q h (q - 1) (p + 1) (by omega) rfl, cochainOf_v, cochainOf_v, cochainOf_v]
  have hsign : j.negOnePow = q.negOnePow * (-p).negOnePow := by
    rw [Int.negOnePow_neg, ← h, Int.negOnePow_add, mul_comm p.negOnePow, mul_assoc,
      Int.units_mul_self, mul_one]
  have hz : ∀ z : P.X p ⟶ T.obj (Y.X q),
      j.negOnePow • z = (q.negOnePow : ℤ) • (-p).negOnePow • z := fun z => by
    rw [← Units.smul_def, smul_smul, hsign]
  have hpart := (map_apply_map_apply U _ _ x).trans (congrArg (mapEval U x)
    (d_totalPart ((Φ.mapHomologicalComplex (up ℤ)).obj Y) i j q (-p) (q - 1) (-(p + 1)) hij
      (by omega) (by omega) (by omega)))
  refine Eq.trans ?_ (congrArg (E p (Y.X q)) (hpart.trans ((map_add (mapEval U x) _ _).trans
    (congrArg (_ + ·) (map_zsmul (mapEval U x) _ _))))).symm
  refine Eq.trans ?_ (map_add (E p (Y.X q)) _ _).symm
  refine congrArg₂ (· + ·) ?_ ?_
  · exact ((congrArg (E p (Y.X q)) (map_apply_map_apply U _ _ x).symm).trans
      (hE p (Y.d (q - 1) q) _)).symm
  · refine Eq.trans ?_ (map_zsmul (E p (Y.X q)) _ _).symm
    exact (hz _).trans (congrArg ((q.negOnePow : ℤ) • ·) ((congrArg (E p (Y.X q))
      (map_apply_map_apply U _ _ x).symm).trans (hd p (Y.X q) _)).symm)

variable (s : Finset ℤ) (hs : ∀ N p, p ∉ s → IsZero ((Φ.obj N).X (-p)))

include hs in
/-- Every cochain comes from one element. -/
theorem bijective_cochainOf (i : ℤ) : Function.Bijective (cochainOf U T E Y i) := by
  classical
  let K : HomologicalComplex₂ A (up ℤ) (up ℤ) := (Φ.mapHomologicalComplex (up ℤ)).obj Y
  have ht : ∀ a ∉ s.image (i + ·), IsZero ((K.X a).X (i - a)) := fun a ha => by
    have := hs (Y.X a) (a - i) fun h => ha (Finset.mem_image.2 ⟨a - i, h, add_sub_cancel i a⟩)
    rwa [neg_sub] at this
  refine ⟨(injective_iff_map_eq_zero _).2 fun (x : U.obj ((K.total (up ℤ)).X i)) hx => ?_,
    fun z => ?_⟩
  · have hproj : ∀ a b (h : a + b = i), mapEval U x (totalPart K a b i h) = 0 →
        mapEval U x (totalProjection K i a) = 0 := fun a b h hx => by
      obtain rfl : b = i - a := by omega
      rwa [totalPart, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_hom, Category.comp_id] at hx
    have hid := mapEval_id U x
    rw [← sum_totalProjection_ιTotal K ht, map_sum] at hid
    refine hid.symm.trans (Finset.sum_eq_zero fun a _ => ?_)
    refine (map_apply_map_apply U _ _ x).symm.trans ((congrArg _ (hproj a (-(a - i)) (by omega)
      ((E (a - i) (Y.X a)).map_eq_zero_iff.1 ?_))).trans (map_zero _))
    exact Cochain.congr_v hx (a - i) a (sub_add_cancel a i)
  · let val : ∀ a, U.obj ((K.X a).X (-(a - i))) := fun a =>
      (E (a - i) (Y.X a)).symm (z.v (a - i) a (sub_add_cancel a i))
    let part : ∀ a, U.obj ((K.total (up ℤ)).X i) := fun a =>
      U.map (K.ιTotal (up ℤ) a (-(a - i)) i (by change a + -(a - i) = i; omega)) (val a)
    refine ⟨∑ a ∈ s.image (i + ·), part a, ?_⟩
    ext p q h : 1
    obtain rfl : p = q - i := by omega
    rw [cochainOf_v]
    refine (congrArg (E (q - i) (Y.X q)) ?_).trans
      ((E (q - i) (Y.X q)).apply_symm_apply (z.v (q - i) q (sub_add_cancel q i)))
    refine (map_sum (U.map (totalPart K q (-(q - i)) i (by omega))).hom _ _).trans ?_
    have hne : ∀ a, a ≠ q → U.map (totalPart K q (-(q - i)) i (by omega)) (part a) = 0 :=
      fun a ha => (map_apply_map_apply U _ _ _).trans ((congrArg (mapEval U (val a))
        (ι_totalPart_ne K q (-(q - i)) a (-(a - i)) i (by omega) (by omega) ha)).trans
          (map_zero _))
    have hself : U.map (totalPart K q (-(q - i)) i (by omega)) (part q) = val q :=
      (map_apply_map_apply U _ _ _).trans ((congrArg (mapEval U (val q))
        (ι_totalPart_self K q (-(q - i)) i (by omega))).trans (mapEval_id U _))
    by_cases hq : q ∈ s.image (i + ·)
    · exact (Finset.sum_eq_single_of_mem q hq fun a _ ha => hne a ha).trans hself
    · have hN := hs (Y.X q) (q - i) fun hm =>
        hq (Finset.mem_image.2 ⟨q - i, hm, add_sub_cancel i q⟩)
      exact (Finset.sum_eq_zero fun a ha => hne a fun e => hq (e ▸ ha)).trans
        (((mapEval_id U (val q)).symm.trans (congrArg _ (hN.eq_of_src _ 0))).trans
          (map_zero _)).symm

variable {Y} {Y' : CochainComplex B ℤ}

include hE hd hs in
/-- **The totalised maps detect**: if the totalisation of `Φ` sends a map to a quasi-isomorphism,
every relative cocycle of the maps out of `P` is a relative coboundary. -/
theorem isHomQuasiIso_of_finTot (g : Y ⟶ Y')
    (hg : QuasiIso ((U.mapHomologicalComplex (up ℤ)).map ((finTot Φ).map g))) :
    IsHomQuasiIso P ((T.mapHomologicalComplex (up ℤ)).map g) := by
  intro l n m o hl hn hm a b ha hab
  obtain ⟨x, rfl⟩ := (bijective_cochainOf U T E Y s hs m).2 a
  obtain ⟨y, rfl⟩ := (bijective_cochainOf U T E Y' s hs n).2 b
  rw [δ_cochainOf U T E hE hd Y m o hm x, map_eq_zero_iff _
    (bijective_cochainOf U T E Y s hs o).1] at ha
  rw [δ_cochainOf U T E hE hd Y' n m hn y, ← cochainOf_map U T E hE Y g m x, ← map_add,
    map_eq_zero_iff _ (bijective_cochainOf U T E Y' s hs m).1] at hab
  obtain ⟨x', y', h1, h2⟩ := (CochainComplex.quasiIso_iff_relativeBoundary _).1 hg l n m o hl hn hm
    x y ha hab
  refine ⟨cochainOf U T E Y n x', cochainOf U T E Y' l y', ?_, ?_⟩
  · exact (δ_cochainOf U T E hE hd Y n m hn x').trans ((congrArg _ h1).trans (map_neg _ _))
  · rw [← cochainOf_map U T E hE Y g n x', δ_cochainOf U T E hE hd Y' l n hl y', ← map_add]
    exact congrArg _ h2

end Cochains

universe u v

open FoamCat.Webster

variable {k : Type v} [Field k] {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {ℬ : ℤ → Submodule k B} [GradedAlgebra ℬ]
  (φ : A →ₐ[k] Aᵐᵒᵖ) (hφ : ∀ n, ∀ a ∈ 𝒜 n, unop (φ a) ∈ 𝒜 n)
  (ψ : B →ₐ[k] Bᵐᵒᵖ) (hψ : ∀ n, ∀ b ∈ ℬ n, unop (ψ b) ∈ ℬ n)

/-- A left module as a right one, without grading. -/
def rightForget :
    (GradedModuleCatB.isFiniteDimensional k ℬ).FullSubcategory ⥤ ModuleCat.{u} Bᵐᵒᵖ where
  obj N := ModuleCat.of Bᵐᵒᵖ ((FoamCat.Webster.toRight ψ hψ).obj N.obj : Type u)
  map g := ModuleCat.ofHom ((FoamCat.Webster.toRight ψ hψ).map g.hom).1
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (rightForget (ℬ := ℬ) ψ hψ).Additive where
  map_add := rfl

variable (W : ChainComplex (GradedModuleCatB (Submodule.tensorGrading 𝒜 ℬ)) ℤ)

/-- The right modules of a complex of bimodules, as a cochain complex. -/
def rightComplex : CochainComplex (ModuleCat.{u} Bᵐᵒᵖ) ℤ where
  X p := ModuleCat.of Bᵐᵒᵖ (resBimodule ψ hψ W (-p)).carrier
  d i j := ModuleCat.ofHom (RightGradedModuleCat.GradedBimodule.toRightHom
    (resMap ψ hψ W (-i) (-j))).1
  shape i j hij := ModuleCat.hom_ext (LinearMap.ext fun x =>
    congrArg (fun e : W.X (-i) ⟶ W.X (-j) => e.1 x) (W.shape (-i) (-j) fun h => hij (by
      change -j + 1 = -i at h
      change i + 1 = j
      omega)))
  d_comp_d' i j l _ _ := ModuleCat.hom_ext (LinearMap.ext fun x =>
    congrArg (fun e : W.X (-i) ⟶ W.X (-l) => e.1 x) (W.d_comp_d (-i) (-j) (-l)))

variable [hW : ∀ q, Module.Finite k (RestrictScalars k A (resBimodule ψ hψ W q).carrier)]

/-- The values of the maps out of a term are the maps of right modules without grading. -/
def homMapEquiv (p : ℤ) (N : (GradedModuleCatB.isFiniteDimensional k ℬ).FullSubcategory) :
    (((homComplexFunctor φ hφ ψ hψ W).obj N).X (-p)).obj ≃+
      ((rightComplex ψ hψ W).X p ⟶ (rightForget ψ hψ).obj N) where
  toFun f := ModuleCat.ofHom (asHomMap f)
  invFun g := g.hom
  map_add' _ _ := rfl

/-- The value at an element of a map times a sign. -/
theorem units_smul_apply {M N : (GradedModuleCatB.isFiniteDimensional k 𝒜).FullSubcategory}
    (a : ℤˣ) (f : M ⟶ N) (x : M.obj) : (a • f).hom.1 x = (a : ℤ) • f.hom.1 x :=
  map_zsmul (AddMonoidHom.mk' (fun f : M ⟶ N => f.hom.1 x) fun _ _ => rfl) _ _

/-- The maps of right modules are natural. -/
theorem homMapEquiv_map (p : ℤ)
    {N N' : (GradedModuleCatB.isFiniteDimensional k ℬ).FullSubcategory} (b : N ⟶ N')
    (x : (((homComplexFunctor φ hφ ψ hψ W).obj N).X (-p)).obj) :
    homMapEquiv φ hφ ψ hψ W p N' ((((homComplexFunctor φ hφ ψ hψ W).map b).f (-p)).hom.1 x) =
      homMapEquiv φ hφ ψ hψ W p N x ≫ (rightForget ψ hψ).map b :=
  rfl

/-- The differentials agree up to the sign. -/
theorem homMapEquiv_d (p : ℤ) (N : (GradedModuleCatB.isFiniteDimensional k ℬ).FullSubcategory)
    (x : (((homComplexFunctor φ hφ ψ hψ W).obj N).X (-(p + 1))).obj) :
    homMapEquiv φ hφ ψ hψ W p N
        ((((homComplexFunctor φ hφ ψ hψ W).obj N).d (-(p + 1)) (-p)).hom.1 x) =
      (-p).negOnePow • ((rightComplex ψ hψ W).d p (p + 1) ≫
        homMapEquiv φ hφ ψ hψ W (p + 1) N x) :=
  (congrArg (homMapEquiv φ hφ ψ hψ W p N) (units_smul_apply _ _ x)).trans (map_zsmul _ _ _)

end FloerLinks.Webster

end
