/-
The zero set of a function as a structured simplex of bordisms.
-/
import Canon.Bordism.Higher.Structured
import Canon.Lemmas.Bordism.Higher.GraphBox
import Canon.Lemmas.Bordism.Higher.PBordSimplex
import Canon.Lemmas.Bordism.Higher.StrHomeomorph
import Canon.Lemmas.Bordism.Higher.StrBox
import Canon.Lemmas.Topology.VectorBundleSum
import Canon.Topology.OrthonormalFrameBundle.Action
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Zero sets of functions as structured bordisms

The zero set in a family of boxes of a smooth function `F` on `ℝ × ℝⁿ × ℝ^(l+1)` is an
`l`-simplex of bordisms as soon as it is bounded and the vertical derivative of `F` does not
vanish on it, also not in the directions left free at a cut. A continuous field of linear maps to
`ℝⁿ` that are injective on the vertical kernels, followed by a continuous family of frames of a
bundle, is a structure on it. More generally this holds for `r` equations on `ℝ^r × ℝⁿ × ℝ^(l+1)`
with surjective vertical derivative, and a continuous field of linear maps to the fibres of the
bundle that are injective on the kernels.

## Main results

* `FusionFieldTheory.exists_kernelSimplex`: the structured simplex of `r` equations.
* `FusionFieldTheory.exists_equationSimplex`: the structured simplex.
-/

open Bundle Module Set HigherBord
open scoped ContDiff

noncomputable section

namespace FusionFieldTheory

variable {n l : ℕ} {X : Type} [TopologicalSpace X] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]

/-- **The zero set of `r` equations as a structured simplex of bordisms**, with the vertical
vector `v` at `x` sent to `A x v`. -/
theorem exists_kernelSimplex {r : ℕ} {F : Ambient r n l → Fin r → ℝ} (hF : ContDiff ℝ ∞ F)
    {K : Fin n → ℕ} (I : ∀ i, IntSimplex (K i) l)
    (hbdd : Bornology.IsBounded
      (Prod.fst '' {x : Total r n l | x.2 ∈ boxFamily I ∧ F x.toAmbient = 0}))
    (hreg : ∀ x : Total r n l, x.2 ∈ boxFamily I → F x.toAmbient = 0 →
      ∀ y, ∃ u t, fderiv ℝ F x.toAmbient (u, t, 0) = y)
    (hcut : ∀ x : Total r n l, x.2 ∈ boxFamily I → F x.toAmbient = 0 → ∀ i j,
      (I i).a j x.2.2 ≤ x.2.1 i → x.2.1 i ≤ (I i).b j x.2.2 →
      ∀ y, ∃ u t, (∀ i', i ≤ i' → t i' = 0) ∧ fderiv ℝ F x.toAmbient (u, t, 0) = y)
    {g : {x : Total r n l // x.2 ∈ boxFamily I ∧ F x.toAmbient = 0} → X} (hg : Continuous g)
    (A : ∀ x, ((Fin r → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] E (g x))
    (hA : Continuous fun z : {x : Total r n l // x.2 ∈ boxFamily I ∧ F x.toAmbient = 0} ×
      ((Fin r → ℝ) × (Fin n → ℝ)) =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (g z.1) (A z.1 z.2))
    (hAinj : ∀ x v, fderiv ℝ F x.1.toAmbient (v.1, v.2, 0) = 0 → A x v = 0 → v = 0) :
    ∃ σ : StrSimplex (EuclideanSpace ℝ (Fin n)) E r n n K l, σ.I = I ∧
      σ.M = {x : Total r n l | x.2 ∈ boxFamily I ∧ F x.toAmbient = 0} ∧
      σ.graphInf = {z | ∃ (x : {x : Total r n l // x.2 ∈ boxFamily I ∧ F x.toAmbient = 0})
        (v : (Fin r → ℝ) × (Fin n → ℝ)), fderiv ℝ F x.1.toAmbient (v.1, v.2, 0) = 0 ∧
        z = ((Total.toInf x.1, (extendZero r v.1, v.2)),
          (⟨g x, A x v⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E))} := by
  let M : Set (Total r n l) := {x | x.2 ∈ boxFamily I ∧ F x.toAmbient = 0}
  have hamb : Continuous (Total.toAmbient : Total r n l → Ambient r n l) :=
    continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
  -- the equations
  let σs : Ambient r n l →L[ℝ] ℝ := ∑ i, coordS r n l i
  have hσs : ∀ v, σs v = ∑ i, v.2.2 i := fun v => by simp [σs]
  let G : Ambient r n l → Fin (r + 1) → ℝ := fun v => Fin.cons (σs v - 1) (F v)
  have hGs : ContDiff ℝ ∞ G := contDiff_pi.2 fun i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [G, Fin.cons_zero]
      exact σs.contDiff.sub contDiff_const
    · simp only [G, Fin.cons_succ]
      exact contDiff_pi.1 hF j
  have hG : ∀ y v, fderiv ℝ G y v = Fin.cons (σs v) (fderiv ℝ F y v) := fun y v => by
    funext i
    have h : HasFDerivAt G (fderiv ℝ G y) y := (hGs.differentiable (by simp) y).hasFDerivAt
    refine Fin.cases ?_ (fun j => ?_) i
    · have h0 := (hasFDerivAt_pi'.1 h 0).unique
        ((σs.hasFDerivAt.sub_const 1).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun v => by simp [G]))
      simpa using congrArg (fun T => T v) h0
    · have h1 := (hasFDerivAt_pi'.1 h j.succ).unique
        ((hasFDerivAt_pi'.1 (hF.differentiable (by simp) y).hasFDerivAt j).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun v => by simp [G]))
      simpa using congrArg (fun T => T v) h1
  obtain ⟨W, hWo, hW⟩ := exists_isOpen_ambient_box r I
  have hMW : Total.toAmbient '' M ∩ W = G ⁻¹' {0} ∩ W := by
    ext v
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hv⟩
      refine ⟨funext fun i => ?_, hv⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · show σs x.toAmbient - 1 = 0
        rw [hσs]
        exact sub_eq_zero.2 x.2.2.2
      · simpa [G] using congrFun hx.2 j
    · rintro ⟨hv, hv'⟩
      have h1 : ∑ i, v.2.2 i = 1 := (hσs v).symm.trans (sub_eq_zero.1 (congrFun hv 0))
      exact ⟨⟨(v.1, v.2.1, ⟨v.2.2, h1⟩), ⟨(hW _).1 hv',
        funext fun j => by simpa [G, Total.toAmbient] using congrFun hv j.succ⟩, rfl⟩, hv'⟩
  -- a vector with given box and simplex coordinates killed by `F`
  have hadd : ∀ (y : Ambient r n l) (u : Fin r → ℝ) (t : Fin n → ℝ) (w : Ambient r n l),
      fderiv ℝ F y (u, t, 0) = -fderiv ℝ F y w → fderiv ℝ F y (w + (u, t, 0)) = 0 :=
    fun y u t w h => by rw [map_add, h, add_neg_cancel]
  have hσ0 : ∀ u t, σs ((u, t, 0) : Ambient r n l) = 0 := fun u t => by simp [hσs]
  have hGe : ∀ y w, fderiv ℝ F y w = 0 → σs w = 0 → fderiv ℝ G y w = 0 := fun y w h h' => by
    rw [hG, h, h']
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  have hloc : ∀ x ∈ M, IsLocalEquation (Total.toAmbient '' M) x.toAmbient G := by
    refine fun x hx => ⟨hGs, fun y => ?_, W, hWo, (hW x).2 hx.1, hMW⟩
    let w : Ambient r n l := (0, 0, Pi.single 0 (y 0))
    obtain ⟨u, t, h⟩ := hreg x hx.1 hx.2 (Fin.tail y - fderiv ℝ F x.toAmbient w)
    refine ⟨w + (u, t, 0), ?_⟩
    rw [hG, map_add, map_add, h, hσ0, add_zero, add_sub_cancel,
      show σs w = y 0 by simp [hσs, w], Fin.cons_self_tail]
  have hdim : r + 1 + (n + l) = finrank ℝ (Ambient r n l) := by rw [finrank_coords]; omega
  have hker : ∀ x ∈ M, ∀ v, fderiv ℝ G x.toAmbient v = 0 →
      v.2.2 ∈ simplexDirection l := fun x _ v hv => by
    rw [hG] at hv
    exact (mem_simplexDirection _).2 ((hσs v).symm.trans (congrFun hv 0))
  let τ : PBordSimplex r n n K l :=
    { I := I
      M := M
      subset_box := fun x hx => hx.1
      isBounded := hbdd
      isClosed := fun x hx hxb => ⟨hxb, closure_minimal
        (t := {y : Total r n l | F y.toAmbient = 0}) (fun _ hy => hy.2)
        (isClosed_eq (hF.continuous.comp hamb) continuous_const) hx⟩
      proper := fun J hJ hJc => by
        have h : M ∩ Prod.snd ⁻¹' J = {y : Total r n l | F y.toAmbient = 0} ∩ Prod.snd ⁻¹' J :=
          Subset.antisymm (inter_subset_inter_left _ fun _ hy => hy.2)
            fun y hy => ⟨⟨hJ hy.2, hy.1⟩, hy.2⟩
        refine (hbdd.isCompact_closure.prod hJc).of_isClosed_subset
          (h ▸ (isClosed_eq (hF.continuous.comp hamb) continuous_const).inter
            (hJc.isClosed.preimage continuous_snd)) fun y hy => ⟨?_, hy.2⟩
        exact subset_closure ⟨y, hy.1, rfl⟩
      submersion := fun x hx => by
        refine ⟨mem_image_of_mem _ hx, r + 1, _, hdim, hloc x hx, hker x hx, fun w hw => ?_⟩
        obtain ⟨u, t, h⟩ := hreg x hx.1 hx.2 (-fderiv ℝ F x.toAmbient (0, 0, w))
        refine ⟨(0, 0, w) + (u, t, 0), hGe _ _ (hadd _ u t _ h) ?_, ?_⟩
        · rw [map_add, hσ0, add_zero, hσs]
          exact (mem_simplexDirection _).1 hw
        · simp [simplexProj]
      cut_submersive := fun i j x hx h1 h2 => by
        refine ⟨mem_image_of_mem _ hx, r + 1, _, hdim, hloc x hx,
          fun v hv => ⟨trivial, hker x hx v hv⟩, fun w hw => ?_⟩
        let w₀ : Fin n → ℝ := fun i' => if h : i ≤ i' then w.1 ⟨i', h⟩ else 0
        obtain ⟨u, t, ht, h⟩ := hcut x hx.1 hx.2 i j h1 h2 (-fderiv ℝ F x.toAmbient (0, w₀, w.2))
        refine ⟨(0, w₀, w.2) + (u, t, 0), hGe _ _ (hadd _ u t _ h) ?_, ?_⟩
        · rw [map_add, hσ0, add_zero, hσs]
          exact (mem_simplexDirection _).1 hw.2
        · refine Prod.ext (funext fun i' => ?_) ?_
          · show w₀ i'.1 + t i'.1 = w.1 i'
            rw [ht _ i'.2, add_zero]
            exact dif_pos i'.2
          · simp [cutProj] }
  -- the structure
  have hvert : ∀ x ∈ M, ∀ v, v ∈ verticalSpace M x ↔
      fderiv ℝ F x.toAmbient (v.1, v.2, 0) = 0 := fun x hx v => by
    change (v.1, v.2, (0 : Fin (l + 1) → ℝ)) ∈ tangentSpace (Total.toAmbient '' M) _ ↔ _
    rw [tangentSpace_eq_ker (hloc x hx) (mem_image_of_mem _ hx), LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe]
    exact ⟨fun h => funext fun j => by simpa [hG] using congrFun h j.succ,
      fun h => hGe _ _ h (hσ0 _ _)⟩
  let D : ∀ x : τ.M, verticalSpace τ.M x.1 →ₗ[ℝ] E (g x) := fun x =>
    (A x).comp (Submodule.subtype _)
  have hinj : ∀ x, Function.Injective (D x) := fun x =>
    (injective_iff_map_eq_zero (D x)).2 fun v hv =>
      Subtype.ext (hAinj x v.1 ((hvert x.1 x.2 v.1).1 v.2) hv)
  have hsurj : ∀ x, Function.Bijective (D x) := fun x => by
    have e := FiberBundle.trivializationAt (EuclideanSpace ℝ (Fin n)) E (g x)
    let L : E (g x) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      ((FiberBundle.trivializationAt (EuclideanSpace ℝ (Fin n)) E (g x)).linearEquivAt ℝ (g x)
        (FiberBundle.mem_baseSet_trivializationAt' _))
    have : FiniteDimensional ℝ (verticalSpace τ.M x.1) := inferInstance
    have : FiniteDimensional ℝ (E (g x)) := L.symm.finiteDimensional
    exact ⟨hinj x, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (((τ.finrank_verticalSpace x.2).trans finrank_euclideanSpace_fin.symm).trans
        L.finrank_eq.symm)).1 (hinj x)⟩
  let triv : ∀ x : τ.M, verticalSpace τ.M x.1 ≃ₗ[ℝ] E (g x) := fun x =>
    LinearEquiv.ofBijective _ (hsurj x)
  have hv : Continuous fun v : verticalBundle τ.M =>
      ((⟨v.1.1, v.2.1⟩ : τ.M), v.1.2) :=
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtype_val)
  let σ : StrSimplex (EuclideanSpace ℝ (Fin n)) E r n n K l :=
    StrSimplex.ofContinuous τ g hg triv (hA.comp hv)
  refine ⟨σ, rfl, rfl, Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨w, rfl⟩
    exact ⟨⟨w.1.1, w.2.1⟩, w.1.2, (hvert w.1.1 w.2.1 w.1.2).1 w.2.2, rfl⟩
  · rintro _ ⟨x, v, hv, rfl⟩
    exact ⟨⟨(x.1, v), x.2, (hvert x.1 x.2 v).2 hv⟩, rfl⟩

/-- **The zero set of a function as a structured simplex of bordisms**, with the vertical vector
`v` at `x` sent to the vector with coordinates `L x v` in the frame `e x`. -/
theorem exists_equationSimplex {F : Ambient 1 n l → ℝ} (hF : ContDiff ℝ ∞ F) {K : Fin n → ℕ}
    (I : ∀ i, IntSimplex (K i) l)
    (hbdd : Bornology.IsBounded
      (Prod.fst '' {x : Total 1 n l | x.2 ∈ boxFamily I ∧ F x.toAmbient = 0}))
    (hreg : ∀ x : Total 1 n l, x.2 ∈ boxFamily I → F x.toAmbient = 0 →
      ∃ u t, fderiv ℝ F x.toAmbient (u, t, 0) ≠ 0)
    (hcut : ∀ x : Total 1 n l, x.2 ∈ boxFamily I → F x.toAmbient = 0 → ∀ i j,
      (I i).a j x.2.2 ≤ x.2.1 i → x.2.1 i ≤ (I i).b j x.2.2 →
      ∃ u t, (∀ i', i ≤ i' → t i' = 0) ∧ fderiv ℝ F x.toAmbient (u, t, 0) ≠ 0)
    (L : Ambient 1 n l → ((Fin 1 → ℝ) × (Fin n → ℝ)) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hL : Continuous fun z : Ambient 1 n l × ((Fin 1 → ℝ) × (Fin n → ℝ)) => L z.1 z.2)
    (hLinj : ∀ x : Total 1 n l, x.2 ∈ boxFamily I → F x.toAmbient = 0 → ∀ v,
      fderiv ℝ F x.toAmbient (v.1, v.2, 0) = 0 → L x.toAmbient v = 0 → v = 0)
    (e : C({x : Total 1 n l // x.2 ∈ boxFamily I ∧ F x.toAmbient = 0},
      OrthonormalFrameB n E)) :
    ∃ σ : StrSimplex (EuclideanSpace ℝ (Fin n)) E 1 n n K l, σ.I = I ∧
      σ.M = {x : Total 1 n l | x.2 ∈ boxFamily I ∧ F x.toAmbient = 0} ∧
      σ.graphInf = {z | ∃ (x : {x : Total 1 n l // x.2 ∈ boxFamily I ∧ F x.toAmbient = 0})
        (v : (Fin 1 → ℝ) × (Fin n → ℝ)), fderiv ℝ F x.1.toAmbient (v.1, v.2, 0) = 0 ∧
        z = ((Total.toInf x.1, (extendZero 1 v.1, v.2)),
          (⟨(e x).proj, (e x).basis.repr.symm (L x.1.toAmbient v)⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin n)) E))} := by
  have hamb : Continuous (Total.toAmbient : Total 1 n l → Ambient 1 n l) :=
    continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_snd)))
  let G : Ambient 1 n l → Fin 1 → ℝ := fun v _ => F v
  have hGd : ∀ y v, fderiv ℝ G y v = fun _ => fderiv ℝ F y v := fun y v => by
    rw [show G = fun v (_ : Fin 1) => F v from rfl,
      fderiv_pi fun _ => hF.differentiable (by simp) y]
    rfl
  have hiff : ∀ x : Ambient 1 n l, G x = 0 ↔ F x = 0 :=
    fun x => ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩
  have hd0 : ∀ y v, fderiv ℝ G y v = 0 ↔ fderiv ℝ F y v = 0 := fun y v => by
    rw [hGd]
    exact ⟨fun h => congrFun h 0, fun h => funext fun _ => h⟩
  have hsol : ∀ (y : Ambient 1 n l) (u : Fin 1 → ℝ) (t : Fin n → ℝ) (c : Fin 1 → ℝ),
      fderiv ℝ F y (u, t, 0) ≠ 0 →
      let α := c 0 / fderiv ℝ F y (u, t, 0)
      fderiv ℝ G y ((α • u, α • t, 0) : Ambient 1 n l) = c := fun y u t c h => by
    intro α
    rw [hGd, show ((α • u, α • t, 0) : Ambient 1 n l) = α • (u, t, 0) by simp, map_smul,
      smul_eq_mul, div_mul_cancel₀ _ h]
    exact funext fun i => congrArg c (Subsingleton.elim 0 i)
  let ι : {x : Total 1 n l // x.2 ∈ boxFamily I ∧ G x.toAmbient = 0} →
      {x : Total 1 n l // x.2 ∈ boxFamily I ∧ F x.toAmbient = 0} :=
    fun x => ⟨x.1, x.2.1, (hiff _).1 x.2.2⟩
  have hι : Continuous ι := continuous_subtype_val.subtype_mk _
  obtain ⟨σ, hσI, hσM, hσ⟩ := exists_kernelSimplex (E := E) (F := G) (contDiff_pi.2 fun _ => hF) I
    (by simpa only [hiff] using hbdd)
    (fun x h1 h2 c => by
      obtain ⟨u, t, h⟩ := hreg x h1 ((hiff _).1 h2)
      exact ⟨_, _, hsol _ u t c h⟩)
    (fun x h1 h2 i j h3 h4 c => by
      obtain ⟨u, t, ht, h⟩ := hcut x h1 ((hiff _).1 h2) i j h3 h4
      exact ⟨_, _, fun i' hi => by simp [ht i' hi], hsol _ u t c h⟩)
    (g := fun x => (e (ι x)).proj) (OrthonormalFrameB.continuous_proj.comp (e.continuous.comp hι))
    (fun x => (e (ι x)).basis.repr.symm.toLinearEquiv.toLinearMap.comp
      (L x.1.toAmbient).toLinearMap)
    ((continuous_totalSpace_sum_smul (F := EuclideanSpace ℝ (Fin n)) (E := E)
      Finset.univ (f := fun z : {x : Total 1 n l // x.2 ∈ boxFamily I ∧ G x.toAmbient = 0} ×
        ((Fin 1 → ℝ) × (Fin n → ℝ)) => (e (ι z.1)).proj)
      (OrthonormalFrameB.continuous_proj.comp (e.continuous.comp (hι.comp continuous_fst)))
      (fun (i : Fin n) _ => ((continuous_apply i).comp
        ((EuclideanSpace.equiv (Fin n) ℝ).continuous.comp (hL.comp
          ((hamb.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)))))
      (fun (i : Fin n) _ => (OrthonormalFrameB.continuous_basis_apply i).comp
        (e.continuous.comp (hι.comp continuous_fst)))).congr fun z =>
      congrArg (TotalSpace.mk _) ((e (ι z.1)).basis.sum_repr_symm (L z.1.1.toAmbient z.2)))
    fun x v hv h => hLinj x.1 x.2.1 ((hiff _).1 x.2.2) v ((hd0 _ _).1 hv)
      ((e (ι x)).basis.repr.symm.map_eq_zero_iff.1 h)
  refine ⟨σ, hσI, by simpa only [hiff] using hσM, hσ.trans (Set.ext fun z => ⟨?_, ?_⟩)⟩
  · rintro ⟨x, v, hv, rfl⟩
    exact ⟨ι x, v, (hd0 _ _).1 hv, rfl⟩
  · rintro ⟨x, v, hv, rfl⟩
    exact ⟨⟨x.1, x.2.1, (hiff _).2 x.2.2⟩, v, (hd0 _ _).2 hv, rfl⟩

end FusionFieldTheory
