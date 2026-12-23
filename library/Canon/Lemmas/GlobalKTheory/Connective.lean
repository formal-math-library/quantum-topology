import Canon.Lemmas.GlobalKTheory.ConfigurationTopology
import Canon.Lemmas.GlobalKTheory.Fock
import Canon.Lemmas.GlobalKTheory.Labels
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Continuity of the action and of the multiplication on `C(Sym(ℂⁿ), Sⁿ)`

Both are continuous on the compact pieces of configurations with bounded degree and boundedly
many labels, hence continuous; for the multiplication this uses that the product of two spaces
exhausted by compact Hausdorff pieces is again so exhausted.
-/

open Topology Set
open scoped OnePoint
open scoped InnerProductSpace Matrix

noncomputable section

namespace GlobalKTheory

open Config

variable {n p k : ℕ}

/-- The rank-one operator `u ↦ ⟪a, u⟫ b` depends continuously on `a` and `b`. -/
theorem continuous_rankOne {X U : Type*} [TopologicalSpace X] [NormedAddCommGroup U]
    [InnerProductSpace ℂ U] {a b : X → U} (ha : Continuous a) (hb : Continuous b) :
    Continuous fun x => ContinuousLinearMap.smulRight (innerSL ℂ (a x)) (b x) :=
  ((ContinuousLinearMap.smulRightL ℂ U U).continuous₂).comp
    (((innerSL ℂ).continuous.comp ha).prodMk hb)

/-- The space `C(Sym(ℂⁿ), Sⁿ)`. -/
abbrev Level (n : ℕ) : Type := LabelledConfiguration (Fock n) (OnePoint (Fin n → ℝ)) ∞

/-- `C(Sym(ℂⁿ), Sⁿ)` is Hausdorff. -/
instance t2Space_level (n : ℕ) : T2Space (Level n) := Config.t2Space

/-- `C(Sym(ℂⁿ), Sⁿ)` is the colimit of the pieces of bounded degree. -/
theorem isCompactColimit_level (n : ℕ) :
    IsCompactColimit (stage (K := OnePoint (Fin n → ℝ)) ∞ (Fock.degreeLE n)) :=
  Config.isCompactColimit _ Fock.degreeLE_mono fun S hS => Fock.exists_le_degreeLE S

/-- A map is continuous on the range of a map out of a compact space into a Hausdorff one when
the composite is continuous. -/
theorem continuousOn_range_of_comp {A X Z : Type*} [TopologicalSpace A] [CompactSpace A]
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Z] {Φ : A → X} (hΦ : Continuous Φ)
    {f : X → Z} (hf : Continuous (f ∘ Φ)) : ContinuousOn f (range Φ) := by
  refine continuousOn_iff_continuous_domRestrict.2 ?_
  have hc : Continuous (rangeFactorization Φ) := hΦ.subtype_mk _
  exact (hc.isClosedMap.isQuotientMap hc rangeFactorization_surjective).continuous_iff.2 hf

/-- The unit point is the class of the line of `1`. -/
theorem unitPoint_eq_mk' (n : ℕ) (v : OnePoint (Fin n → ℝ))
    (C : OrthogonalConfiguration (Fock n) (Option (Fin 1)) none)
    (hC : C.space (some 0) = ℂ ∙ (1 : Fock n)) :
    LabelledConfiguration.mk' ∞ (fun _ => v) C = unitPoint n v := by
  classical
  refine ext_off_base fun b hb => ?_
  rw [space_mk' _ _ hb]
  show _ = if b = v ∧ b ≠ ∞ then _ else _
  by_cases hv : b = v
  · subst hv
    rw [if_pos ⟨rfl, hb⟩]
    simp [Fin.exists_fin_one, iSup_unique, hC]
  · rw [if_neg fun h => hv h.1]
    simp [Ne.symm hv]

/-- The unit point depends continuously on the point of the sphere. -/
theorem continuous_unitPoint (n : ℕ) : Continuous (unitPoint n) := by
  set C : OrthogonalConfiguration (Fock n) (Option (Fin 1)) none :=
    { space := fun o => o.elim ⊥ fun _ => ℂ ∙ (1 : Fock n)
      space_basepoint := rfl
      pairwise_isOrtho := fun a b hab => by
        rcases a with _ | a
        · exact Submodule.isOrtho_bot_left
        rcases b with _ | b
        · exact Submodule.isOrtho_bot_right
        exact absurd (by rw [Subsingleton.elim a b]) hab
      finiteDimensional_iSup := Submodule.finiteDimensional_of_le (S₂ := ℂ ∙ (1 : Fock n))
        (iSup_le fun o => by cases o; exacts [bot_le, le_rfl]) }
  have h : Continuous fun v : OnePoint (Fin n → ℝ) =>
      LabelledConfiguration.mk' ∞ (fun _ : Fin 1 => v) C :=
    continuous_mk'_of (k := fun v _ => v) (F := fun _ => C) (ℂ ∙ (1 : Fock n))
      (continuous_pi fun _ => continuous_id)
      (fun _ a => by cases a; exacts [bot_le, le_rfl]) fun _ => continuous_const
  have e : unitPoint n = fun v => LabelledConfiguration.mk' ∞ (fun _ : Fin 1 => v) C :=
    funext fun v => (unitPoint_eq_mk' n v C rfl).symm
  rw [e]
  exact h

/-- The action on a class. -/
theorem levelAct_mk' {i : ℕ} (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (k : Fin i → OnePoint (Fin n → ℝ))
    (C : OrthogonalConfiguration (Fock n) (Option (Fin i)) none) :
    levelAct A (LabelledConfiguration.mk' ∞ k C) =
      LabelledConfiguration.mk' ∞ (fun a => OnePoint.map (A.1 *ᵥ ·) (k a))
        (imageConfig A id Function.injective_id rfl C) := by
  refine ext_off_base fun b hb => ?_
  have hb' : pullLabel A b ≠ ∞ := fun h => hb <| by
    have := (map_eq_iff_pullLabel A ∞ b).2 h
    exact this.symm
  show (OrthogonalConfiguration.space _ (pullLabel A b)).map _ = _
  rw [space_mk' _ _ hb', space_mk' _ _ hb, Submodule.map_iSup]
  refine iSup_congr fun a => ?_
  rw [Submodule.map_iSup]
  refine iSup_congr_Prop ?_ fun _ => rfl
  rw [map_eq_iff_pullLabel A (k a) b, eq_comm]

/-- The projection onto the image of a member, through an orthonormal basis. -/
theorem projection_imageConfig {M : Type*} {m₀ : M} (W : Submodule ℂ (Fock n))
    [FiniteDimensional ℂ W] (A : Matrix.orthogonalGroup (Fin n) ℝ)
    (C : OrthogonalConfiguration (Fock n) M m₀) (hC : ∀ a, C.space a ≤ W) (a : M) :
    (imageConfig A id Function.injective_id rfl C).projection a =
      ∑ b, ContinuousLinearMap.smulRight (innerSL ℂ (Fock.act A.1 (stdOrthonormalBasis ℂ W b : Fock n)))
        (Fock.act A.1 (C.projection a (stdOrthonormalBasis ℂ W b : Fock n))) := by
  ext x
  simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply]
  refine projection_eq _ a (Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _
    ⟨_, projection_mem C a _, rfl⟩) ?_
  rintro _ ⟨z, hz, rfl⟩
  show ⟪x - _, Fock.act A.1 z⟫_ℂ = 0
  rw [inner_sub_left, sum_inner]
  simp only [inner_smul_left, Fock.inner_act A.2, inner_projection C a _ hz, inner_conj_symm]
  conv_lhs => arg 1; rw [← Fock.sum_basis W (hC a hz), map_sum, inner_sum]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [map_smul, inner_smul_right, mul_comm, sub_self]

/-- The projections of the transported configurations depend continuously on the matrix and the
parameter. -/
theorem continuous_projection_imageConfig {X : Type*} [TopologicalSpace X]
    (W : Submodule ℂ (Fock n)) [FiniteDimensional ℂ W] {i : ℕ}
    {A : X → Matrix.orthogonalGroup (Fin n) ℝ}
    {C : X → OrthogonalConfiguration (Fock n) (Option (Fin i)) none} (hA : Continuous A)
    (hC : ∀ x a, (C x).space a ≤ W) (hP : ∀ a, Continuous fun x => (C x).projection a)
    (a : Option (Fin i)) :
    Continuous fun x => (imageConfig (A x) id Function.injective_id rfl (C x)).projection a := by
  simp only [fun x => projection_imageConfig W (A x) (C x) (hC x) a]
  refine continuous_finsetSum _ fun b _ => ?_
  set e := stdOrthonormalBasis ℂ W
  have h1 : Continuous fun x => Fock.act (A x).1 (e b : Fock n) :=
    (Fock.continuous_act _).comp hA
  have hexp : ∀ x, Fock.act (A x).1 ((C x).projection a (e b : Fock n)) =
      ∑ c, ⟪(e c : Fock n), (C x).projection a (e b : Fock n)⟫_ℂ •
        Fock.act (A x).1 (e c : Fock n) := fun x => by
    conv_lhs => rw [← Fock.sum_basis W (hC x a (projection_mem _ a (e b : Fock n)))]
    simp only [map_sum, map_smul]
    rfl
  have h2 : Continuous fun x => Fock.act (A x).1 ((C x).projection a (e b : Fock n)) := by
    simp only [hexp]
    refine continuous_finsetSum _ fun c _ => ?_
    have hi : Continuous fun x => ⟪(e c : Fock n), (C x).projection a (e b : Fock n)⟫_ℂ :=
      continuous_const.inner ((hP a).clm_apply continuous_const)
    have ha : Continuous fun x => Fock.act (A x).1 (e c : Fock n) :=
      (Fock.continuous_act _).comp hA
    exact hi.smul ha
  exact continuous_rankOne h1 h2

/-- The transport of a class of the `i`-th piece is continuous. -/
theorem continuous_levelAct_point (n i : ℕ) :
    Continuous fun x : Matrix.orthogonalGroup (Fin n) ℝ ×
      Param (Fock.degreeLE n i) (OnePoint (Fin n → ℝ)) i => levelAct x.1 (x.2.point ∞) := by
  have e : (fun x : Matrix.orthogonalGroup (Fin n) ℝ ×
      Param (Fock.degreeLE n i) (OnePoint (Fin n → ℝ)) i => levelAct x.1 (x.2.point ∞)) =
      fun x => LabelledConfiguration.mk' ∞ (fun a => OnePoint.map (x.1.1 *ᵥ ·) (x.2.1 a))
        (imageConfig x.1 id Function.injective_id rfl x.2.config) :=
    funext fun x => levelAct_mk' x.1 x.2.1 x.2.config
  rw [e]
  refine continuous_mk'_of (Fock.degreeLE n i) ?_ (fun x a => ?_) fun a => ?_
  · exact continuous_pi fun a => Continuous.comp (continuous_sphere_act n)
      (continuous_fst.prodMk ((continuous_apply a).comp (continuous_fst.comp continuous_snd)))
  · rintro _ ⟨y, hy, rfl⟩
    exact Fock.act_mem_degreeLE _ (x.2.config_le a hy)
  · exact continuous_projection_imageConfig (Fock.degreeLE n i) continuous_fst
      (fun x => x.2.config_le) (fun a => (Param.continuous_projection a).comp continuous_snd) a

/-- The orthogonal action on `C(Sym(ℂⁿ), Sⁿ)` is continuous. -/
theorem continuous_levelAct (n : ℕ) :
    Continuous fun x : Matrix.orthogonalGroup (Fin n) ℝ × Level n => levelAct x.1 x.2 := by
  have := OrthogonalSpectrum.compactSpace_orthogonalGroup n
  refine IsCompactColimit.continuous_prod (IsCompactColimit.univ _) (isCompactColimit_level n)
    fun i => ?_
  have := Param.compactSpace (K := OnePoint (Fin n → ℝ)) (Fock.degreeLE n i) i
  have hΦ : Continuous (Prod.map id (Param.point ∞) : Matrix.orthogonalGroup (Fin n) ℝ ×
      Param (Fock.degreeLE n i) (OnePoint (Fin n → ℝ)) i →
        Matrix.orthogonalGroup (Fin n) ℝ × Level n) :=
    continuous_id.prodMap (Param.continuous_point ∞ _)
  have h := continuousOn_range_of_comp hΦ
    (f := fun x : Matrix.orthogonalGroup (Fin n) ℝ × Level n => levelAct x.1 x.2)
    (continuous_levelAct_point n i)
  rwa [Set.range_prodMap, range_id] at h

/-- The pairs of labels of a product of two classes. -/
def pairIdx {i j : ℕ} : Option (Fin (i * j)) → Option (Fin i) × Option (Fin j)
  | none => (none, none)
  | some q => (some (finProdFinEquiv.symm q).1, some (finProdFinEquiv.symm q).2)

/-- The pairs of labels determine the index. -/
theorem pairIdx_injective {i j : ℕ} : Function.Injective (pairIdx (i := i) (j := j)) := by
  rintro (_ | a) (_ | b) h
  · rfl
  · exact absurd (congrArg Prod.fst h) (by simp [pairIdx])
  · exact absurd (congrArg Prod.fst h) (by simp [pairIdx])
  · exact congrArg some (finProdFinEquiv.symm.injective
      (Prod.ext (Option.some.inj (congrArg Prod.fst h)) (Option.some.inj (congrArg Prod.snd h))))

/-- The index of the basepoint. -/
theorem pairIdx_none {i j : ℕ} : pairIdx (none : Option (Fin (i * j))) = (none, none) := rfl

/-- The product of two classes. -/
theorem levelMul_mk' {i j : ℕ} (h : n + p = k) (u : Fin i → OnePoint (Fin n → ℝ))
    (v : Fin j → OnePoint (Fin p → ℝ)) (C : OrthogonalConfiguration (Fock n) (Option (Fin i)) none)
    (D : OrthogonalConfiguration (Fock p) (Option (Fin j)) none) :
    levelMul h (LabelledConfiguration.mk' ∞ u C) (LabelledConfiguration.mk' ∞ v D) =
      LabelledConfiguration.mk' ∞ (fun q => OrthogonalSpectrum.sphereJoin h
          (u (finProdFinEquiv.symm q).1) (v (finProdFinEquiv.symm q).2))
        (prodConfig h pairIdx pairIdx_injective pairIdx_none C D) := by
  refine ext_off_base fun b hb => ?_
  induction b using OnePoint.rec with
  | infty => exact absurd rfl hb
  | coe w =>
    show subspaceProduct h _ _ = _
    rw [space_mk' _ _ hb]
    have h1 : (splitLabel h (w : OnePoint (Fin k → ℝ))).1 ≠ ∞ := OnePoint.coe_ne_infty _
    have h2 : (splitLabel h (w : OnePoint (Fin k → ℝ))).2 ≠ ∞ := OnePoint.coe_ne_infty _
    simp only [subspaceProduct, space_mk' _ _ h1, space_mk' _ _ h2, Submodule.map_iSup,
      Submodule.iSup_mul, Submodule.mul_iSup]
    refine le_antisymm (iSup₂_le fun c hc => iSup₂_le fun a ha => ?_) (iSup₂_le fun q hq => ?_)
    · refine le_iSup₂_of_le (finProdFinEquiv (a, c)) ?_ ?_
      · rw [Equiv.symm_apply_apply, sphereJoin_eq_iff h _ _ hb, ha, hc]
      · simp only [prodConfig, subspaceProduct, pairIdx, Equiv.symm_apply_apply]
        rfl
    · obtain ⟨hu, hv⟩ := Prod.mk.inj ((sphereJoin_eq_iff h _ _ hb).1 hq)
      exact le_iSup₂_of_le (finProdFinEquiv.symm q).2 hv.symm
        (le_iSup₂_of_le (finProdFinEquiv.symm q).1 hu.symm le_rfl)

/-- The projection onto a product of members, through orthonormal bases. -/
theorem projection_prodConfig {M L L' : Type*} {m₀ : M} {l₀ : L} {l₀' : L'} (h : n + p = k)
    (g : M → L × L') (hg : Function.Injective g) (hg₀ : g m₀ = (l₀, l₀'))
    (V : Submodule ℂ (Fock n)) (W : Submodule ℂ (Fock p)) [FiniteDimensional ℂ V]
    [FiniteDimensional ℂ W] (C : OrthogonalConfiguration (Fock n) L l₀)
    (D : OrthogonalConfiguration (Fock p) L' l₀') (hC : ∀ a, C.space a ≤ V)
    (hD : ∀ a, D.space a ≤ W) (q : M) :
    (prodConfig h g hg hg₀ C D).projection q =
      ∑ a, ∑ b, ContinuousLinearMap.smulRight (innerSL ℂ (Fock.mulMap h
          (stdOrthonormalBasis ℂ V a : Fock n) (stdOrthonormalBasis ℂ W b : Fock p)))
        (Fock.mulMap h (C.projection (g q).1 (stdOrthonormalBasis ℂ V a : Fock n))
          (D.projection (g q).2 (stdOrthonormalBasis ℂ W b : Fock p))) := by
  ext x
  simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply]
  refine projection_eq _ q (Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
    Submodule.smul_mem _ _ (mulMap_mem_subspaceProduct h (projection_mem _ _ _)
      (projection_mem _ _ _))) fun z hz => ?_
  refine subspaceProduct_induction h (C := fun z => ⟪x - _, z⟫_ℂ = 0) (fun s hs t ht => ?_)
    (fun u v hu hv => by rw [inner_add_right, hu, hv, add_zero]) hz
  simp only [inner_sub_left, sum_inner, inner_smul_left, Fock.inner_mulMap,
    inner_projection C _ _ hs, inner_projection D _ _ ht, inner_conj_symm]
  have he : ⟪x, Fock.mulMap h s t⟫_ℂ = ∑ a, ∑ b,
      ⟪(stdOrthonormalBasis ℂ V a : Fock n), s⟫_ℂ * (⟪(stdOrthonormalBasis ℂ W b : Fock p), t⟫_ℂ *
        ⟪x, Fock.mulMap h (stdOrthonormalBasis ℂ V a : Fock n)
          (stdOrthonormalBasis ℂ W b : Fock p)⟫_ℂ) := by
    conv_lhs => rw [← Fock.sum_basis V (hC _ hs), ← Fock.sum_basis W (hD _ ht)]
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, inner_sum,
      inner_smul_right, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [he, sub_eq_zero]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

/-- The projections of products of configurations depend continuously on the factors. -/
theorem continuous_projection_prodConfig {X : Type*} [TopologicalSpace X] (h : n + p = k)
    (V : Submodule ℂ (Fock n)) (W : Submodule ℂ (Fock p)) [FiniteDimensional ℂ V]
    [FiniteDimensional ℂ W] {i j : ℕ}
    {C : X → OrthogonalConfiguration (Fock n) (Option (Fin i)) none}
    {D : X → OrthogonalConfiguration (Fock p) (Option (Fin j)) none}
    (hC : ∀ x a, (C x).space a ≤ V) (hD : ∀ x a, (D x).space a ≤ W)
    (hP : ∀ a, Continuous fun x => (C x).projection a)
    (hQ : ∀ a, Continuous fun x => (D x).projection a) (q : Option (Fin (i * j))) :
    Continuous fun x =>
      (prodConfig h pairIdx pairIdx_injective pairIdx_none (C x) (D x)).projection q := by
  simp only [fun x => projection_prodConfig (m₀ := none) h pairIdx pairIdx_injective pairIdx_none
    V W (C x) (D x) (hC x) (hD x) q]
  refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ => ?_
  have hu : Continuous fun x =>
      (C x).projection (pairIdx q).1 (stdOrthonormalBasis ℂ V a : Fock n) :=
    (hP (pairIdx q).1).clm_apply continuous_const
  have hv : Continuous fun x =>
      (D x).projection (pairIdx q).2 (stdOrthonormalBasis ℂ W b : Fock p) :=
    (hQ (pairIdx q).2).clm_apply continuous_const
  have huv := Continuous.comp (Fock.continuous_mulMap h) (hu.prodMk hv)
  exact continuous_rankOne (continuous_const (y := Fock.mulMap h
    (stdOrthonormalBasis ℂ V a : Fock n) (stdOrthonormalBasis ℂ W b : Fock p))) huv

/-- The product of two classes of the `i`-th pieces is continuous. -/
theorem continuous_levelMul_point (h : n + p = k) (i : ℕ) :
    Continuous fun x : Param (Fock.degreeLE n i) (OnePoint (Fin n → ℝ)) i ×
      Param (Fock.degreeLE p i) (OnePoint (Fin p → ℝ)) i =>
        levelMul h (x.1.point ∞) (x.2.point ∞) := by
  have e : (fun x : Param (Fock.degreeLE n i) (OnePoint (Fin n → ℝ)) i ×
      Param (Fock.degreeLE p i) (OnePoint (Fin p → ℝ)) i =>
        levelMul h (x.1.point ∞) (x.2.point ∞)) =
      fun x => LabelledConfiguration.mk' ∞ (fun q => OrthogonalSpectrum.sphereJoin h
          (x.1.1 (finProdFinEquiv.symm q).1) (x.2.1 (finProdFinEquiv.symm q).2))
        (prodConfig h pairIdx pairIdx_injective pairIdx_none x.1.config x.2.config) :=
    funext fun x => levelMul_mk' h x.1.1 x.2.1 x.1.config x.2.config
  rw [e]
  refine continuous_mk'_of (Fock.degreeLE k (i + i)) ?_ (fun x q => ?_) fun q => ?_
  · refine continuous_pi fun q => ?_
    have hu : Continuous fun x : Param (Fock.degreeLE n i) (OnePoint (Fin n → ℝ)) i ×
        Param (Fock.degreeLE p i) (OnePoint (Fin p → ℝ)) i =>
        (x.1.1 (finProdFinEquiv.symm q).1, x.2.1 (finProdFinEquiv.symm q).2) :=
      ((continuous_apply _).comp (continuous_fst.comp continuous_fst)).prodMk
        ((continuous_apply _).comp (continuous_fst.comp continuous_snd))
    exact Continuous.comp (continuous_sphereJoin h) hu
  · intro z hz
    refine subspaceProduct_induction h (C := fun z => z ∈ Fock.degreeLE k (i + i))
      (fun s hs t ht => ?_) (fun u v hu hv => Submodule.add_mem _ hu hv) hz
    exact Fock.mul_mem_degreeLE (Fock.incl_mem_degreeLE _ (x.1.config_le _ hs))
      (Fock.incl_mem_degreeLE _ (x.2.config_le _ ht))
  · exact continuous_projection_prodConfig h (Fock.degreeLE n i) (Fock.degreeLE p i)
      (fun x => x.1.config_le) (fun x => x.2.config_le)
      (fun a => (Param.continuous_projection a).comp continuous_fst)
      (fun a => (Param.continuous_projection a).comp continuous_snd) q

/-- The multiplication of `C(Sym(ℂⁿ), Sⁿ)` and `C(Sym(ℂᵖ), Sᵖ)` is continuous. -/
theorem continuous_levelMul (h : n + p = k) :
    Continuous fun x : Level n × Level p => levelMul h x.1 x.2 := by
  refine IsCompactColimit.continuous_prod (isCompactColimit_level n) (isCompactColimit_level p)
    fun i => ?_
  have := Param.compactSpace (K := OnePoint (Fin n → ℝ)) (Fock.degreeLE n i) i
  have := Param.compactSpace (K := OnePoint (Fin p → ℝ)) (Fock.degreeLE p i) i
  have hΦ : Continuous (Prod.map (Param.point ∞) (Param.point ∞) :
      Param (Fock.degreeLE n i) (OnePoint (Fin n → ℝ)) i ×
        Param (Fock.degreeLE p i) (OnePoint (Fin p → ℝ)) i → Level n × Level p) :=
    (Param.continuous_point ∞ _).prodMap (Param.continuous_point ∞ _)
  have h' := continuousOn_range_of_comp hΦ
    (f := fun x : Level n × Level p => levelMul h x.1 x.2) (continuous_levelMul_point h i)
  rwa [Set.range_prodMap] at h'

end GlobalKTheory
