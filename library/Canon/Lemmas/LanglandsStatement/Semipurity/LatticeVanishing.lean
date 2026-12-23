import Canon.Lemmas.LanglandsStatement.Semipurity.InducedTorsion
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Vanishing of extensions of modules with stable lattices by torsion modules

Let `w_j`, `j < e`, be commuting elements of `D` lifting derivations dual to functions `z_j`. If
a finitely generated module is the union of finitely generated `R`-submodules stable under the
`w_j`, it has no extensions below degree `e` by modules on which the `z_j` act locally
nilpotently. For a module equivariant for a group with open orbit on a smooth `Y` this is the
bound on cohomology with supports in a subvariety of `Y`.

## Main results

* `Semipurity.subsingleton_ext_of_isLatticeModule`: the vanishing.
-/

universe t w u

open CategoryTheory Abelian TensorProduct CochainComplex

open scoped ModuleCat

noncomputable section

namespace Semipurity

section

variable {R D : Type*} [CommRing R] [Ring D] (ψ : R →+* D) {N : Type*} [AddCommGroup N]
  [Module D N]

/-- The combinations of finitely many vectors by functions. -/
def combination {r : ℕ} (m : Fin r → N) : (Fin r → R) →+ N :=
  AddMonoidHom.mk' (fun c => ∑ a, ψ (c a) • m a) fun c c' => by
    simp only [Pi.add_apply, map_add, add_smul, Finset.sum_add_distrib]

theorem combination_apply {r : ℕ} (m : Fin r → N) (c : Fin r → R) :
    combination ψ m c = ∑ a, ψ (c a) • m a :=
  rfl

theorem smul_mem_range_combination {r : ℕ} {m : Fin r → N} (x : R) {y : N}
    (hy : y ∈ (combination ψ m).range) : ψ x • y ∈ (combination ψ m).range := by
  obtain ⟨c, rfl⟩ := hy
  exact ⟨fun a => x * c a, by
    simp only [combination_apply, Finset.smul_sum, smul_smul, map_mul]⟩

theorem self_mem_range_combination {r : ℕ} (m : Fin r → N) (a : Fin r) :
    m a ∈ (combination ψ m).range := by
  classical
  exact ⟨Pi.single a 1, by
    rw [combination_apply, Finset.sum_eq_single a (fun b _ hb => by
      rw [Pi.single_eq_of_ne hb, map_zero, zero_smul]) fun h => absurd (Finset.mem_univ a) h,
      Pi.single_eq_same, map_one, one_smul]⟩

/-- An operator lifting a derivation keeps combinations of vectors whose images are combinations. -/
theorem smul_range_combination {W : D} {δ : R → R} (hW : ∀ a, W * ψ a = ψ a * W + ψ (δ a))
    {r : ℕ} {m : Fin r → N} (hm : ∀ a, W • m a ∈ (combination ψ m).range) {y : N}
    (hy : y ∈ (combination ψ m).range) : W • y ∈ (combination ψ m).range := by
  obtain ⟨c, rfl⟩ := hy
  rw [combination_apply, Finset.smul_sum]
  refine sum_mem fun a _ => ?_
  rw [smul_smul, hW, add_smul, mul_smul]
  exact add_mem (smul_mem_range_combination ψ _ (hm a))
    (smul_mem_range_combination ψ _ (self_mem_range_combination ψ m a))

/-- Over a Noetherian ring of functions the combinations of finitely many vectors lying in a
submodule are the combinations of finitely many vectors of it. -/
theorem exists_combination_inter [IsNoetherianRing R] (K : Submodule D N) {r : ℕ}
    (m : Fin r → N) : ∃ (r' : ℕ) (g : Fin r' → K),
      ∀ y : K, y ∈ (combination ψ g).range ↔ (y : N) ∈ (combination ψ m).range := by
  let := Module.compHom N ψ
  let G : Submodule R N :=
    { carrier := {y | y ∈ (combination ψ m).range ∧ y ∈ K}
      zero_mem' := ⟨zero_mem _, zero_mem _⟩
      add_mem' := fun h h' => ⟨add_mem h.1 h'.1, add_mem h.2 h'.2⟩
      smul_mem' := fun x y h => ⟨smul_mem_range_combination ψ x h.1, K.smul_mem (ψ x) h.2⟩ }
  have hG : G ≤ Submodule.span R (Set.range m) := fun y hy =>
    (Submodule.mem_span_range_iff_exists_fun R).2 hy.1
  have := isNoetherian_of_le (s := G) hG (ht := isNoetherian_span_of_finite R (Set.finite_range m))
  obtain ⟨r', g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.1
    (Module.Finite.iff_fg.1 (inferInstance : Module.Finite R G))
  have hgG : ∀ a, g a ∈ G := fun a => hg.le (Submodule.subset_span ⟨a, rfl⟩)
  refine ⟨r', fun a => ⟨g a, (hgG a).2⟩, fun y => ⟨?_, fun hy => ?_⟩⟩
  · rintro ⟨c, rfl⟩
    rw [combination_apply, Submodule.coe_sum]
    exact sum_mem fun a _ => smul_mem_range_combination ψ (c a) (hgG a).1
  · have hyG : (y : N) ∈ Submodule.span R (Set.range g) :=
      hg.symm.le (show (y : N) ∈ G from ⟨hy, y.2⟩)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).1 hyG
    refine ⟨c, Subtype.ext ?_⟩
    rw [combination_apply, Submodule.coe_sum]
    exact hc

/-- A finitely generated module that is the union of finitely generated submodules over the
functions stable under the vector fields. -/
def IsLatticeModule {e : ℕ} (w : Fin e → D) (N : Type*) [AddCommGroup N] [Module D N] : Prop :=
  Module.Finite D N ∧ ∀ s : Finset N, ∃ (r : ℕ) (m : Fin r → N),
    (∀ x ∈ s, x ∈ (combination ψ m).range) ∧ ∀ j a, w j • m a ∈ (combination ψ m).range

end

variable {k : Type t} [Field k] {R D : Type u} [CommRing R] [Ring D] {ψ : R →+* D} [Module R D]
  [SMulCommClass R D D] (hright : ∀ (r : R) (P : D), r • P = P * ψ r) {e : ℕ} {w : Fin e → D}
  {δ : Fin e → Derivation ℤ R R}
  (hw : ∀ j a, w j * ψ a = ψ a * w j + ψ (δ j a)) (hwc : ∀ i j, Commute (w i) (w j))
  (hfin : ∀ s : Finset D, ∃ (r : ℕ) (t : Fin r → D), (∀ P ∈ s, P ∈ (combination ψ t).range) ∧
    (∀ j a, w j * t a - t a * w j ∈ (combination ψ t).range) ∧
    ∀ a x, t a * ψ x ∈ (combination ψ t).range)

section

variable {F : Type u} [AddCommGroup F] [Module R F] {wF : Fin e → F →+ F}
  (hwF : ∀ j a m, wF j (a • m) = a • wF j m + δ j a • m)

include hright hfin in
/-- The quotient of an induced module by the induced endomorphisms is a lattice module. -/
theorem isLatticeModule_induced [Module.Finite R F] :
    IsLatticeModule ψ w ((D ⊗[R] F) ⧸ ⨆ l, LinearMap.range (inducedEnd hright hw hwF l)) := by
  classical
  let U := ⨆ l, LinearMap.range (inducedEnd hright hw hwF l)
  obtain ⟨r, p, hp⟩ := Module.Finite.exists_fin' R F
  let g : Fin r → F := fun c => p (Pi.single c 1)
  have hsurj : Function.Surjective (U.mkQ ∘ₗ (inducedMap (D := D) p).hom ∘ₗ
      (inducedPiEquiv (D := D) (R := R) r).symm.toLinearMap) :=
    (U.mkQ_surjective.comp (LinearMap.lTensor_surjective D hp)).comp
      (inducedPiEquiv (D := D) (R := R) r).symm.surjective
  refine ⟨Module.Finite.of_surjective _ hsurj, fun s => ?_⟩
  choose c hc using hsurj
  have happ : ∀ d : Fin r → D, (U.mkQ ∘ₗ (inducedMap (D := D) p).hom ∘ₗ
      (inducedPiEquiv (D := D) (R := R) r).symm.toLinearMap) d =
        ∑ i, U.mkQ (d i ⊗ₜ[R] g i) := fun d => by
    change U.mkQ ((inducedMap (D := D) p).hom (∑ i, d i ⊗ₜ[R] (Pi.single i 1 : Fin r → R))) = _
    rw [map_sum, map_sum]
    rfl
  obtain ⟨q, T, hT, hTw, hTψ⟩ :=
    hfin (s.biUnion fun x => Finset.univ.image fun i => c x i)
  let n : Fin (q * r) → (D ⊗[R] F) ⧸ U := fun i =>
    U.mkQ (T (finProdFinEquiv.symm i).1 ⊗ₜ[R] g (finProdFinEquiv.symm i).2)
  have hn : ∀ a i, U.mkQ (T a ⊗ₜ[R] g i) ∈ (combination ψ n).range := fun a i => by
    have := self_mem_range_combination ψ n (finProdFinEquiv (a, i))
    simpa only [n, Equiv.symm_apply_apply] using this
  have hP : ∀ P ∈ (combination ψ T).range, ∀ i, U.mkQ (P ⊗ₜ[R] g i) ∈ (combination ψ n).range := by
    rintro _ ⟨d, rfl⟩ i
    rw [combination_apply, TensorProduct.sum_tmul, map_sum]
    refine sum_mem fun a _ => ?_
    rw [← smul_tmul', map_smul]
    exact smul_mem_range_combination ψ _ (hn a i)
  refine ⟨q * r, n, fun x hx => ?_, fun j i => ?_⟩
  · rw [← hc x, happ]
    exact sum_mem fun i _ => hP _ (hT _ (Finset.mem_biUnion.2
      ⟨x, hx, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)) i
  · obtain ⟨⟨a, i⟩, rfl⟩ := finProdFinEquiv.surjective i
    have hmem : inducedEnd hright hw hwF j (T a ⊗ₜ[R] g i) ∈ U :=
      Submodule.mem_iSup_of_mem j ⟨_, rfl⟩
    have h : w j • U.mkQ (T a ⊗ₜ[R] g i) = U.mkQ ((w j * T a - T a * w j) ⊗ₜ[R] g i) +
        U.mkQ (T a ⊗ₜ[R] wF j (g i)) := by
      rw [← map_smul, ← map_add, ← sub_eq_zero, ← map_sub]
      refine (Submodule.Quotient.mk_eq_zero U).2 ?_
      convert hmem using 1
      rw [smul_tmul', smul_eq_mul, inducedEnd_tmul, sub_tmul]
      abel
    simp only [n, Equiv.symm_apply_apply]
    rw [h]
    refine add_mem (hP _ (hTw j a) i) ?_
    obtain ⟨v, hv⟩ := hp (wF j (g i))
    rw [← hv, pi_eq_sum_univ' v, map_sum, tmul_sum, map_sum]
    refine sum_mem fun l _ => ?_
    rw [map_smul, ← smul_tmul, hright]
    exact hP _ (hTψ a _) l

omit [Module R D] [SMulCommClass R D D] in
include hw in
/-- A submodule of a lattice module over a Noetherian ring is one. -/
theorem IsLatticeModule.submodule [IsNoetherianRing R] [IsNoetherianRing D] {N : Type u}
    [AddCommGroup N] [Module D N] (hN : IsLatticeModule ψ w N) (K : Submodule D N) :
    IsLatticeModule ψ w K := by
  have := hN.1
  refine ⟨Module.Finite.iff_fg.2 (IsNoetherian.noetherian K), fun s => ?_⟩
  obtain ⟨r, m, hs, hm⟩ := hN.2 (s.map (Function.Embedding.subtype _))
  obtain ⟨r', g, hg⟩ := exists_combination_inter ψ K m
  exact ⟨r', g, fun x hx => (hg x).2 (hs _ (Finset.mem_map_of_mem _ hx)), fun j a =>
    (hg _).2 (smul_range_combination ψ (hw j) (hm j)
      ((hg _).1 (self_mem_range_combination ψ g a)))⟩

end

variable {B : Type*} (b : Module.Basis (B × (Fin e →₀ ℕ)) R D)
  (hb : ∀ β α j, b (β, α + Finsupp.single j 1) = b (β, α) * w j)
  {z : Fin e → R} (hdual : ∀ i j, δ j (z i) = if i = j then 1 else 0)
  [CharZero k] [Algebra k D] [HasExt.{w} (ModuleCat.{u} D)]
  [IsNoetherianRing R] [IsNoetherianRing D]
  {L : ModuleCat.{u} D} (hL : ∀ j (ℓ : L), ∃ a : ℕ, ψ (z j ^ a) • ℓ = 0)

variable (k) in
omit [IsNoetherianRing D] in
include k hright hw hwc hfin hb hdual hL in
/-- A lattice module is a quotient of one without extensions below degree `e` by a torsion
module. -/
theorem exists_cover {M : ModuleCat.{u} D} (hM : IsLatticeModule ψ w M) :
    ∃ (N : ModuleCat.{u} D) (p : N ⟶ M), Function.Surjective p.hom ∧ IsLatticeModule ψ w N ∧
      ∀ i, i < e → Subsingleton (Ext.{w} N L i) := by
  classical
  obtain ⟨s, hs⟩ := hM.1.fg_top
  obtain ⟨r, m, hsm, hm⟩ := hM.2 s
  let := Module.compHom M ψ
  let F : Submodule R M := Submodule.span R (Set.range m)
  have hF : ∀ y, y ∈ F ↔ y ∈ (combination ψ m).range := fun y =>
    (Submodule.mem_span_range_iff_exists_fun R).trans Iff.rfl
  have : Module.Finite R F := Module.Finite.span_of_finite R (Set.finite_range m)
  let wF : Fin e → F →+ F := fun j => AddMonoidHom.mk'
    (fun y => ⟨w j • (y : M), (hF _).2 (smul_range_combination ψ (hw j) (hm j) ((hF _).1 y.2))⟩)
    fun y y' => Subtype.ext (smul_add (w j) (y : M) y')
  have hwF : ∀ j a y, wF j (a • y) = a • wF j y + δ j a • y := fun j a y => Subtype.ext <| by
    change w j • ψ a • (y : M) = ψ a • w j • (y : M) + ψ (δ j a) • (y : M)
    rw [smul_smul, smul_smul, hw, add_smul]
  have hwFc : ∀ i j y, wF i (wF j y) = wF j (wF i y) := fun i j y => Subtype.ext <| by
    change w i • w j • (y : M) = w j • w i • (y : M)
    rw [smul_smul, smul_smul, (hwc i j).eq]
  let U := ⨆ l, LinearMap.range (inducedEnd hright hw hwF l)
  let π : (D ⊗[R] F) →ₗ[D] M :=
    { toFun := TensorProduct.liftAddHom
        (AddMonoidHom.mk' (fun P => AddMonoidHom.mk' (fun y : F => P • (y : M))
          fun y y' => smul_add P (y : M) y') fun P P' => AddMonoidHom.ext fun y => add_smul P P' (y : M))
        fun a P y => by
          change (a • P) • (y : M) = P • ψ a • (y : M)
          rw [hright, smul_smul]
      map_add' := map_add _
      map_smul' := fun Q x => by
        rw [RingHom.id_apply]
        induction x using TensorProduct.induction_on with
        | zero => simp
        | tmul P y =>
          rw [smul_tmul', smul_eq_mul]
          exact mul_smul Q P (y : M)
        | add x x' hx hx' => rw [smul_add, map_add, hx, hx', map_add, smul_add] }
  have hU : U ≤ LinearMap.ker π := iSup_le fun l => by
    rintro _ ⟨x, rfl⟩
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul P y =>
      rw [LinearMap.mem_ker, inducedEnd_tmul, map_sub, sub_eq_zero]
      exact mul_smul P (w l) (y : M)
    | add x x' hx hx' => rw [map_add]; exact add_mem hx hx'
  let N := ModuleCat.of D ((D ⊗[R] F) ⧸ U)
  let p : N ⟶ M := ModuleCat.ofHom (U.liftQ π hU)
  have hp : Function.Surjective p.hom := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hs]
    refine Submodule.span_le.2 fun x hx => ⟨U.mkQ ((1 : D) ⊗ₜ[R] ⟨x, (hF x).2 (hsm x hx)⟩), ?_⟩
    exact one_smul D x
  exact ⟨N, p, hp, isLatticeModule_induced hright hw hfin hwF,
    fun i hi => subsingleton_ext_induced k hright hw hwc b hb hdual hL hwF hwFc hi⟩

variable (k) in
include k hright hw hwc hfin hb hdual hL in
/-- A lattice module has no extensions below degree `e` by a module torsion along the `z_j`. -/
theorem subsingleton_ext_of_isLatticeModule : ∀ (i : ℕ) {M : ModuleCat.{u} D},
    IsLatticeModule ψ w M → i < e → Subsingleton (Ext.{w} M L i)
  | 0, M, hM, hi => by
    obtain ⟨N, p, hp, -, hN⟩ := exists_cover k hright hw hwc hfin b hb hdual hL hM
    have : Epi p := (ModuleCat.epi_iff_surjective _).2 hp
    exact @Function.Injective.subsingleton _ _ _ (Ext.precomp_mk₀_injective_of_epi L p) (hN 0 hi)
  | i + 1, M, hM, hi => by
    obtain ⟨N, p, hp, hlat, hN⟩ := exists_cover k hright hw hwc hfin b hb hdual hL hM
    let K := LinearMap.ker p.hom
    let S : ShortComplex (ModuleCat.{u} D) := ShortComplex.mk
      (ModuleCat.ofHom (X := K) K.subtype) p (ModuleCat.hom_ext (LinearMap.ext fun x => x.2))
    have hS : S.ShortExact :=
      { exact := (ShortComplex.moduleCat_exact_iff _).2 fun x hx => ⟨⟨x, hx⟩, rfl⟩
        mono_f := (ModuleCat.mono_iff_injective _).2 K.injective_subtype
        epi_g := (ModuleCat.epi_iff_surjective _).2 hp }
    refine subsingleton_of_forall_eq 0 fun α => ?_
    have := hN (i + 1) hi
    obtain ⟨β, rfl⟩ := Ext.contravariant_sequence_exact₃ hS L α
      (Subsingleton.elim (α := Ext.{w} N L (i + 1)) _ _) (add_comm 1 i)
    have : Subsingleton (Ext.{w} (ModuleCat.of D K) L i) :=
      subsingleton_ext_of_isLatticeModule i (M := ModuleCat.of D K) (hlat.submodule hw K) (by omega)
    rw [Subsingleton.elim β 0, Ext.comp_zero]

end Semipurity
