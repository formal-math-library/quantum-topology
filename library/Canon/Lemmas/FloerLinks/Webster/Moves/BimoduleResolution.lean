/-
Finite resolutions of bimodules by bimodules projective on the right.
-/
import Canon.FoamCategories.Webster.TensorFunctor
import Canon.Lemmas.GradedModule.Abelian
import Canon.Lemmas.GradedModule.Free
import Canon.Lemmas.GradedModule.IdemModule
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.CategoryTheory.Abelian.Projective.Dimension
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Finite resolutions of bimodules by bimodules projective on the right

Over finite-dimensional graded algebras `A` and `B` a graded bimodule is a graded left module over
`A ⊗ B`, through a reflection `ψ` of `B`, and free modules over `A ⊗ B` are projective as right
`B`-modules. So a graded bimodule of finite projective dimension on the right has a finite graded
resolution by bimodules projective on the right.

## Main definitions

* `FloerLinks.Webster.bimoduleMap`: maps of left modules as maps of bimodules.
* `FloerLinks.Webster.leftOfBimodule`: a bimodule as a left module over `A ⊗ B`.
* `FloerLinks.Webster.bimoduleRightPart`: the underlying right module.

## Main results

* `FloerLinks.Webster.exists_rightResolution`
-/

universe u v

open CategoryTheory MulOpposite
open scoped TensorProduct

noncomputable section

namespace FloerLinks.Webster

open FoamCat.Webster

variable {k : Type v} [Field k] {A B : Type u} [Ring A] [Algebra k A] [Ring B] [Algebra k B]
  {𝒜 : ℤ → Submodule k A} [GradedAlgebra 𝒜] {ℬ : ℤ → Submodule k B} [GradedAlgebra ℬ]
  (ψ : B →ₐ[k] Bᵐᵒᵖ) (hψ : ∀ n, ∀ b ∈ ℬ n, unop (ψ b) ∈ ℬ n)

/-- A map of left modules over `A ⊗ B` as a map of bimodules. -/
def bimoduleMap {N N' : GradedModuleCatB (Submodule.tensorGrading 𝒜 ℬ)} (f : N ⟶ N') :
    bimoduleOfLeft ψ hψ N ⟶ bimoduleOfLeft ψ hψ N' :=
  ⟨f.1.toAddMonoidHom, fun _ x => map_smul f.1 _ (show N from x),
    fun _ x => map_smul f.1 _ (show N from x), f.2⟩

/-- Restriction of left modules over `A ⊗ B` to right modules over `B`. -/
abbrev rightRestrict : ModuleCat.{u} (A ⊗[k] B) ⥤ ModuleCat.{u} Bᵐᵒᵖ :=
  ModuleCat.restrictScalars ((Algebra.TensorProduct.includeRight : B →ₐ[k] A ⊗[k] B).comp
    (AlgHom.opComm ψ)).toRingHom

/-- The underlying right module of a bimodule given as a left module. -/
abbrev bimoduleRightPart (N : GradedModuleCatB (Submodule.tensorGrading 𝒜 ℬ)) :
    ModuleCat.{u} Bᵐᵒᵖ :=
  ModuleCat.of Bᵐᵒᵖ (bimoduleOfLeft ψ hψ N).carrier

variable (hinv : ∀ b, unop (ψ (unop (ψ b))) = b)

include hinv in
/-- A free module over `A ⊗ B` is projective on the right. -/
theorem projective_bimoduleRightPart_free [Module.Finite k A] {T : Type} [Finite T] (d : T → ℤ) :
    Module.Projective Bᵐᵒᵖ
      (bimoduleOfLeft ψ hψ (GradedModuleCatB.free (Submodule.tensorGrading 𝒜 ℬ) d)).carrier := by
  classical
  have := Fintype.ofFinite T
  let e := Module.finBasis k A
  let c : Fin (Module.finrank k A) → (A ⊗[k] B →ₗ[k] B) := fun i =>
    (TensorProduct.lid k B).toLinearMap.comp (LinearMap.rTensor B (e.coord i))
  have hc : ∀ (i : Fin (Module.finrank k A)) (a : A) (b : B),
      c i (a ⊗ₜ[k] b) = e.coord i a • b := fun i a b => TensorProduct.lid_tmul _ _
  have hcm : ∀ (i : Fin (Module.finrank k A)) (b : B) (y : A ⊗[k] B),
      c i (((1 : A) ⊗ₜ[k] b) * y) = b * c i y := fun i b y => by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a b' =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, hc, hc, mul_smul_comm]
    | add y z hy hz => rw [mul_add, map_add, map_add, hy, hz, mul_add]
  have hsum : ∀ y : A ⊗[k] B, ∑ i, e i ⊗ₜ[k] c i y = y := fun y => by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      simp only [hc, ← TensorProduct.smul_tmul, ← TensorProduct.sum_tmul]
      exact congrArg (· ⊗ₜ[k] b) (e.sum_repr a)
    | add y z hy hz =>
      simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, hy, hz]
  let V := (bimoduleOfLeft ψ hψ (GradedModuleCatB.free (Submodule.tensorGrading 𝒜 ℬ) d)).carrier
  let ofV : V → (T → A ⊗[k] B) := fun x => x
  let s : V →ₗ[Bᵐᵒᵖ] (T × Fin (Module.finrank k A) → Bᵐᵒᵖ) :=
    { toFun := fun x ti => ψ (c ti.2 (ofV x ti.1))
      map_add' := fun x y => funext fun ti => by
        show ψ (c ti.2 (ofV x ti.1 + ofV y ti.1)) = _
        rw [map_add, map_add]
        rfl
      map_smul' := fun b x => funext fun ti => by
        show ψ (c ti.2 (((1 : A) ⊗ₜ[k] AlgHom.opComm ψ b) * ofV x ti.1)) =
          b * ψ (c ti.2 (ofV x ti.1))
        rw [hcm, map_mul]
        exact congrArg (· * ψ (c ti.2 (ofV x ti.1))) (unop_injective (hinv (unop b))) }
  let p : (T × Fin (Module.finrank k A) → Bᵐᵒᵖ) →ₗ[Bᵐᵒᵖ] V :=
    { toFun := fun v => (fun t => ∑ i, e i ⊗ₜ[k] AlgHom.opComm ψ (v (t, i)) : T → A ⊗[k] B)
      map_add' := fun v w => funext fun t => by
        show ∑ i, e i ⊗ₜ[k] AlgHom.opComm ψ (v (t, i) + w (t, i)) = _
        simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib]
        rfl
      map_smul' := fun b v => funext fun t => by
        show ∑ i, e i ⊗ₜ[k] AlgHom.opComm ψ (b * v (t, i)) =
          ((1 : A) ⊗ₜ[k] AlgHom.opComm ψ b) * ∑ i, e i ⊗ₜ[k] AlgHom.opComm ψ (v (t, i))
        simp only [map_mul, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul, one_mul] }
  refine Module.Projective.of_split s p (LinearMap.ext fun x => funext fun t => ?_)
  show ∑ i, e i ⊗ₜ[k] AlgHom.opComm ψ (ψ (c i (ofV x t))) = ofV x t
  refine Eq.trans (Finset.sum_congr rfl fun i _ => congrArg (e i ⊗ₜ[k] ·) ?_) (hsum (ofV x t))
  exact hinv _

variable [Module.Finite k A]

include hinv in
/-- A finitely generated module over `A ⊗ B` is covered by one projective on the right, by itself
if it is projective. -/
theorem exists_rightCover (N : GradedModuleCatB (Submodule.tensorGrading 𝒜 ℬ))
    (hN : Module.Finite (A ⊗[k] B) N) :
    ∃ (F : GradedModuleCatB (Submodule.tensorGrading 𝒜 ℬ)) (π : F ⟶ N),
      Module.Finite (A ⊗[k] B) F ∧ Module.Projective Bᵐᵒᵖ (bimoduleOfLeft ψ hψ F).carrier ∧
      Function.Surjective π.1 ∧
      (Module.Projective Bᵐᵒᵖ (bimoduleOfLeft ψ hψ N).carrier → Function.Injective π.1) := by
  classical
  by_cases h : Module.Projective Bᵐᵒᵖ (bimoduleOfLeft ψ hψ N).carrier
  · exact ⟨N, 𝟙 N, hN, h, fun x => ⟨x, rfl⟩, fun _ => fun x y hxy => hxy⟩
  · let : DirectSum.Decomposition N.deg := N.isInternal.chooseDecomposition
    obtain ⟨n, g, d, hg, hgs⟩ :=
      IdemModule.exists_homogeneous_generators (A := A ⊗[k] B) N.deg
    let F := GradedModuleCatB.free (Submodule.tensorGrading 𝒜 ℬ) d
    let π : F ⟶ N := GradedModuleCatB.ofLinearMap
      (Fintype.linearCombination (A ⊗[k] B) g) fun i x hx => by
        change (∑ t, (show Fin n → A ⊗[k] B from x) t • g t) ∈ _
        exact sum_mem fun t _ => by
          have h := N.smul_mem (GradedModuleCatB.mem_free_deg.1 hx t) (hg t)
          rwa [sub_add_cancel] at h
    refine ⟨F, π, inferInstanceAs (Module.Finite (A ⊗[k] B) (Fin n → A ⊗[k] B)),
      projective_bimoduleRightPart_free ψ hψ hinv d,
      LinearMap.range_eq_top.1 (top_unique (hgs.symm.le.trans (Submodule.span_le.2 ?_))),
      fun h' => absurd h' h⟩
    rintro _ ⟨t, rfl⟩
    exact ⟨Pi.single t 1, (Fintype.linearCombination_apply_single (A ⊗[k] B) _ _ _).trans
      (one_smul _ _)⟩

variable [Module.Finite k B] in
include hinv in
/-- **Resolutions of bimodules.** A finitely generated graded bimodule of projective dimension at
most `d` on the right has a graded resolution of length `d` by bimodules projective on the
right. -/
theorem exists_rightResolution (N : GradedModuleCatB (Submodule.tensorGrading 𝒜 ℬ))
    (hN : Module.Finite (A ⊗[k] B) N) (d : ℕ)
    (hd : HasProjectiveDimensionLT (bimoduleRightPart ψ hψ N) (d + 1)) :
    ∃ (Q : ChainComplex (GradedModuleCatB (Submodule.tensorGrading 𝒜 ℬ)) ℤ) (ε : Q.X 0 ⟶ N),
      Q.d 1 0 ≫ ε = 0 ∧
      (∀ q, Module.Finite (A ⊗[k] B) (Q.X q) ∧
        Module.Projective Bᵐᵒᵖ (bimoduleOfLeft ψ hψ (Q.X q)).carrier) ∧
      (∀ q, q < 0 ∨ (d : ℤ) < q → Subsingleton (Q.X q)) ∧
      Function.Surjective ε.1 ∧ (∀ x, ε.1 x = 0 → ∃ y, (Q.d 1 0).1 y = x) ∧
      (∀ i j l : ℤ, 1 ≤ j → j + 1 = i → l + 1 = j → ∀ x, (Q.d j l).1 x = 0 →
        ∃ y, (Q.d i j).1 y = x) := by
  classical
  have : Module.Finite k (A ⊗[k] B) := inferInstance
  have : IsNoetherianRing (A ⊗[k] B) := IsNoetherianRing.of_finite k _
  choose F π hFfin hFproj hsurj hinj using fun M : {M : GradedModuleCatB
    (Submodule.tensorGrading 𝒜 ℬ) // Module.Finite (A ⊗[k] B) M} =>
      exists_rightCover ψ hψ hinv M.1 M.2
  let K : ℕ → {M : GradedModuleCatB (Submodule.tensorGrading 𝒜 ℬ) //
      Module.Finite (A ⊗[k] B) M} := fun n => Nat.rec ⟨N, hN⟩
    (fun _ M => ⟨GradedModuleCatB.kernelObj (π M),
      haveI := hFfin M; GradedModuleCatB.finite_kernelObj (π M)⟩) n
  let δ : ∀ m, F (K (m + 1)) ⟶ F (K m) := fun m =>
    π (K (m + 1)) ≫ GradedModuleCatB.kernelι (π (K m))
  have hδ : ∀ m x, (δ m).1 x = ((π (K (m + 1))).1 x : LinearMap.ker (π (K m)).1).1 :=
    fun m x => rfl
  -- the syzygies lose one dimension at each step
  have hdim : ∀ m ≤ d, HasProjectiveDimensionLT (bimoduleRightPart ψ hψ (K m).1) (d - m + 1) := by
    intro m
    induction m with
    | zero => exact fun _ => hd
    | succ m ih =>
      intro hm
      have h := ih (by omega)
      rw [show d - m + 1 = d - (m + 1) + 2 by omega] at h
      let p := bimoduleRightPart ψ hψ (F (K m))
      have hS : (((LinearMap.shortComplexKer (π (K m)).1).map (rightRestrict ψ))).ShortExact :=
        { exact := (ShortComplex.moduleCat_exact_iff _).2 fun x hx => ⟨⟨x, hx⟩, rfl⟩
          mono_f := (ModuleCat.mono_iff_injective _).2 Subtype.coe_injective
          epi_g := (ModuleCat.epi_iff_surjective _).2 (hsurj (K m)) }
      exact (hS.hasProjectiveDimensionLT_X₃_iff _
        (show Projective p from (IsProjective.iff_projective _).1 (hFproj (K m)))).1 h
  have hzero : ∀ m, d < m → Subsingleton (K m).1 := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      have hp : Module.Projective Bᵐᵒᵖ (bimoduleOfLeft ψ hψ (K m).1).carrier := by
        rcases Nat.lt_or_ge d m with h | h
        · have := ih h
          have : Subsingleton (bimoduleOfLeft ψ hψ (K m).1).carrier := ih h
          infer_instance
        · obtain rfl : m = d := by omega
          have h := hdim m le_rfl
          rw [Nat.sub_self] at h
          exact (IsProjective.iff_projective _).2
            (projective_iff_hasProjectiveDimensionLT_one.2 h)
      exact ⟨fun x y => Subtype.ext (hinj (K m) hp ((LinearMap.mem_ker.1 x.2).trans
        (LinearMap.mem_ker.1 y.2).symm))⟩
  have hzeroF : ∀ m, d < m → Subsingleton (F (K m)) := fun m hm => by
    have := hzero m hm
    have : Subsingleton (bimoduleOfLeft ψ hψ (K m).1).carrier := hzero m hm
    exact (hinj (K m) inferInstance).subsingleton
  let Z := GradedModuleCatB.free (Submodule.tensorGrading 𝒜 ℬ) (fun t : Empty => t.elim)
  let X : ℤ → GradedModuleCatB (Submodule.tensorGrading 𝒜 ℬ) := fun q =>
    match q with
    | Int.ofNat m => F (K m)
    | Int.negSucc _ => Z
  let dX : ∀ q : ℤ, X (q + 1) ⟶ X q := fun q =>
    match q with
    | Int.ofNat m => δ m
    | Int.negSucc _ => 0
  have hsq : ∀ q : ℤ, dX (q + 1) ≫ dX q = 0 := fun q =>
    match q with
    | Int.ofNat m => GradedModuleCatB.hom_ext_apply fun x => by
        exact (congrArg Subtype.val ((π (K (m + 1 + 1))).1 x :
          LinearMap.ker (π (K (m + 1))).1).2 : _)
    | Int.negSucc _ => Limits.comp_zero
  have hd' : ∀ q, (ChainComplex.of X dX hsq).d (q + 1) q = dX q := ChainComplex.of_d X dX
  refine ⟨ChainComplex.of X dX hsq, π (K 0), ?_, fun q => ?_, fun q hq => ?_, hsurj (K 0),
    fun x hx => ?_, fun i j l hj hi hl x hx => ?_⟩
  · rw [show (ChainComplex.of X dX hsq).d 1 0 = dX 0 from hd' 0]
    exact GradedModuleCatB.hom_ext_apply fun x =>
      ((π (K 1)).1 x : LinearMap.ker (π (K 0)).1).2
  · rcases q with m | m
    · exact ⟨hFfin _, hFproj _⟩
    · have : Subsingleton (bimoduleOfLeft ψ hψ Z).carrier :=
        inferInstanceAs (Subsingleton (Empty → A ⊗[k] B))
      exact ⟨inferInstanceAs (Module.Finite (A ⊗[k] B) (Empty → A ⊗[k] B)), inferInstance⟩
  · rcases q with m | m
    · refine hzeroF m ?_
      rcases hq with h | h
      · exact absurd h (by simp)
      · exact Int.ofNat_lt.1 h
    · exact inferInstanceAs (Subsingleton (Empty → A ⊗[k] B))
  · obtain ⟨y, hy⟩ := hsurj (K 1) ⟨x, hx⟩
    refine ⟨y, ?_⟩
    rw [show (ChainComplex.of X dX hsq).d 1 0 = dX 0 from hd' 0]
    exact congrArg Subtype.val hy
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, j = m + 1 := ⟨(j - 1).toNat, by omega⟩
    obtain rfl : i = m + 1 + 1 := hi.symm
    obtain rfl : l = m := by omega
    rw [hd' ((m : ℤ) + 1)]
    rw [hd' (m : ℤ)] at hx
    have hx' : (π (K (m + 1))).1 x = 0 := Subtype.ext hx
    obtain ⟨y, hy⟩ := hsurj (K (m + 1 + 1)) ⟨x, hx'⟩
    exact ⟨y, congrArg Subtype.val hy⟩

/-- A bimodule as a left module over `A ⊗ B`: `a ⊗ b` sends `x` to `a x ψ(b)`. -/
def leftOfBimodule (G : RightGradedModuleCat.GradedBimodule 𝒜 ℬ ℤ) :
    GradedModuleCatB (Submodule.tensorGrading 𝒜 ℬ) :=
  letI : Module k G.carrier := Module.compHom G.carrier (algebraMap k A)
  haveI : IsScalarTower k A G.carrier := ⟨fun r a x => by
    show (r • a) • x = algebraMap k A r • a • x
    rw [Algebra.smul_def, mul_smul]⟩
  haveI : IsScalarTower k Bᵐᵒᵖ G.carrier := ⟨fun r b x => by
    show (r • b) • x = algebraMap k A r • b • x
    rw [G.central r, Algebra.smul_def, mul_smul]
    rfl⟩
  let ρ : A ⊗[k] B →ₐ[k] Module.End k G.carrier :=
    Algebra.TensorProduct.lift (Algebra.lsmul k k G.carrier)
      ((Algebra.lsmul k k G.carrier).comp ψ)
      fun a b => LinearMap.ext fun x => smul_comm a (ψ b) x
  { carrier := G.carrier
    isModule := Module.compHom G.carrier ρ.toRingHom
    deg := G.deg
    isInternal := G.isInternal
    smul_mem := fun {i j t x} ht hx => by
      show ρ t x ∈ G.deg (i + j)
      refine Submodule.tensorGrading_induction (p := fun t => ρ t x ∈ G.deg (i + j)) ?_
        (fun a b hab v hv w hw => ?_) (fun s t hs ht => ?_) (fun r t ht => ?_) ht
      · simp
      · show v • ψ w • x ∈ _
        have h := G.smul_mem hv (G.op_smul_mem (hψ b w hw) hx)
        rw [op_unop, Int.cast_id, Int.cast_id] at h
        rwa [show a + (j + b) = i + j by omega] at h
      · rw [map_add, LinearMap.add_apply]; exact add_mem hs ht
      · rw [map_smul, LinearMap.smul_apply]; exact G.algebraMap_smul_mem r ht }

/-- The identity map from the bimodule of that left module to the bimodule. -/
def toBimodule (G : RightGradedModuleCat.GradedBimodule 𝒜 ℬ ℤ) :
    bimoduleOfLeft ψ hψ (leftOfBimodule ψ hψ G) ⟶ G :=
  ⟨{ toFun := fun x => x, map_zero' := rfl, map_add' := fun _ _ => rfl },
    fun a x => by
      show a • (ψ 1 • (show G.carrier from x)) = a • (show G.carrier from x)
      rw [map_one, one_smul],
    fun b x => by
      show (1 : A) • (ψ (AlgHom.opComm ψ b) • (show G.carrier from x)) =
        b • (show G.carrier from x)
      rw [one_smul]
      exact congrArg (· • (show G.carrier from x)) (unop_injective (hinv (unop b))),
    fun _ _ hx => hx⟩

omit [Module.Finite k A] in
include hinv in
/-- The bimodule of that left module maps bijectively to the bimodule. -/
theorem exists_bijective_toBimodule (G : RightGradedModuleCat.GradedBimodule 𝒜 ℬ ℤ) :
    ∃ f : bimoduleOfLeft ψ hψ (leftOfBimodule ψ hψ G) ⟶ G, Function.Bijective f.1 :=
  ⟨toBimodule ψ hψ hinv G, Function.bijective_id⟩

omit [Module.Finite k A] in
/-- A finite-dimensional bimodule is finitely generated over `A ⊗ B`. -/
theorem finite_leftOfBimodule (G : RightGradedModuleCat.GradedBimodule 𝒜 ℬ ℤ)
    [hG : Module.Finite k (RestrictScalars k A G.carrier)] :
    Module.Finite (A ⊗[k] B) (leftOfBimodule ψ hψ G) := by
  let _ : Module (A ⊗[k] B) (RestrictScalars k (A ⊗[k] B) (leftOfBimodule ψ hψ G)) :=
    RestrictScalars.moduleOrig k (A ⊗[k] B) _
  have : Module.Finite k (RestrictScalars k (A ⊗[k] B) (leftOfBimodule ψ hψ G)) :=
    Module.Finite.of_surjective
      ({ toFun := fun x => x, map_add' := fun _ _ => rfl
         map_smul' := fun r x => by
           show algebraMap k A r • (show G.carrier from x) =
             algebraMap k A r • ψ 1 • (show G.carrier from x)
           rw [map_one, one_smul] } :
        RestrictScalars k A G.carrier →ₗ[k]
          RestrictScalars k (A ⊗[k] B) (leftOfBimodule ψ hψ G))
      fun x => ⟨x, rfl⟩
  exact Module.Finite.of_restrictScalars_finite k (A ⊗[k] B)
    (RestrictScalars k (A ⊗[k] B) (leftOfBimodule ψ hψ G))

end FloerLinks.Webster

end
