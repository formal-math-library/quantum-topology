/-
Maps of a degree that commute with the conjugation maps up to homotopy, and their composition.
-/
import Canon.HeegaardFloer.MinusGrading
import Canon.Lemmas.HeegaardFloer.Conjugation.System

/-!
# Intertwiners

An intertwiner of degree `k` from one vertex to another is an equivariant chain map of that degree
that commutes up to equivariant homotopy with all conjugation maps at the two ends.  Intertwiners
compose when the middle vertex has a conjugation map, and moves give intertwiners, so maps built
from elementary cobordisms at chosen vertices give maps at any vertices.

## Main results

* `FloerTheory.InvolutiveCobordism.IsIntertwiner.comp`: composition, degrees adding.
* `FloerTheory.InvolutiveCobordism.isIntertwiner_of_composite`: moves.
* `FloerTheory.InvolutiveCobordism.exists_intertwiner_of_vertices`: change of vertices.
-/

open scoped Manifold ContDiff
open HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.InvolutiveCobordism

variable {X X' X'' : BasedThreeManifold} {f : Flavour} {s : X.SpinClass} {s' : X'.SpinClass}
  {s'' : X''.SpinClass} {deg : DegreeFamily} {M M' : Type*} [AddCommGroup M] [Module (ZMod 2) M]
  [AddCommGroup M'] [Module (ZMod 2) M']

/-- The map `F` of the complexes at two vertices is an *intertwiner* of degree `k`. -/
structure IsIntertwiner (deg : DegreeFamily) (k : ℚ) (n : FloerVertex X f s)
    (m : FloerVertex X' f s') (F : n.Chains →ₗ[ZMod 2] m.Chains) : Prop where
  /-- It is an equivariant chain map. -/
  chainMap : IsEquivariantChainMap n.chainU n.chainDifferential m.chainU m.chainDifferential F
  /-- It commutes with the conjugation maps up to homotopy. -/
  natural : ∀ ι ι', n.IsConjugationMap ι → m.IsConjugationMap ι' →
    n.AreHomotopic m (F ∘ₗ ι) (ι' ∘ₗ F)
  /-- It has the degree `k`. -/
  degree : n.HasDegree deg m k F

/-- A generator met by a composite is met by the second map at one met by the first. -/
theorem exists_mem_support_comp {A B C : Type*} (F : (A →₀ ZMod 2) →ₗ[ZMod 2] (B →₀ ZMod 2))
    (G : (B →₀ ZMod 2) →ₗ[ZMod 2] (C →₀ ZMod 2)) {a : A} {c : C}
    (h : c ∈ (G (F (Finsupp.single a 1))).support) :
    ∃ b ∈ (F (Finsupp.single a 1)).support, c ∈ (G (Finsupp.single b 1)).support := by
  classical
  by_contra! hno
  refine Finsupp.mem_support_iff.1 h ?_
  conv_lhs => rw [← Finsupp.sum_single (F (Finsupp.single a 1))]
  rw [Finsupp.sum, map_sum, Finsupp.finsetSum_apply]
  refine Finset.sum_eq_zero fun b hb => ?_
  rw [← mul_one ((F (Finsupp.single a 1)) b), ← smul_eq_mul, ← Finsupp.smul_single, map_smul,
    Finsupp.smul_apply, Finsupp.notMem_support_iff.1 (hno b hb), smul_zero]

/-- Degrees add under composition. -/
theorem hasDegree_comp {n : FloerVertex X f s} {m : FloerVertex X' f s'}
    {l : FloerVertex X'' f s''} {k k' : ℚ} {F : n.Chains →ₗ[ZMod 2] m.Chains}
    {G : m.Chains →ₗ[ZMod 2] l.Chains} (hF : n.HasDegree deg m k F)
    (hG : m.HasDegree deg l k' G) : n.HasDegree deg l (k + k') (G ∘ₗ F) := by
  intro p q hq
  obtain ⟨r, hr, hq'⟩ := exists_mem_support_comp F G hq
  rw [hG r q hq', hF p r hr]
  ring

/-- **Intertwiners compose.** -/
theorem IsIntertwiner.comp {n : FloerVertex X f s} {m : FloerVertex X' f s'}
    {l : FloerVertex X'' f s''} {k k' : ℚ} {F : n.Chains →ₗ[ZMod 2] m.Chains}
    {G : m.Chains →ₗ[ZMod 2] l.Chains} (hF : IsIntertwiner deg k n m F)
    (hG : IsIntertwiner deg k' m l G) (hm : ∃ ι, m.IsConjugationMap ι) :
    IsIntertwiner deg (k + k') n l (G ∘ₗ F) := by
  obtain ⟨ι', hι'⟩ := hm
  refine ⟨hG.chainMap.comp hF.chainMap, fun ι ι'' hι hι'' => ?_,
    hasDegree_comp hF.degree hG.degree⟩
  exact (hF.natural ι ι' hι hι').comp_left hG.chainMap |>.trans
    ((hG.natural ι' ι'' hι' hι'').comp_right hF.chainMap)

/-- A map of degree zero homotopic to a composite along moves is an intertwiner. -/
theorem isIntertwiner_of_composite {s : X.SpinClass} (S : IsConjugationSystem f s)
    {n m : FloerVertex X f s} {Φ Φ₀ : n.Chains →ₗ[ZMod 2] m.Chains}
    (hΦ : IsChainMoveComposite n m Φ) (he : n.AreHomotopic m Φ Φ₀)
    (h0 : n.HasDegree deg m 0 Φ₀) : IsIntertwiner deg 0 n m Φ₀ :=
  ⟨he.2.1, fun _ _ hι hι' =>
    ((he.symm.comp_right (S.homotopic_of_isConjugationMap hι hι).1).trans
      (S.natural hι hι' hΦ)).trans (he.comp_left (S.homotopic_of_isConjugationMap hι' hι').1), h0⟩

/-- A chain map commutes with the powers of `U`. -/
theorem apply_pow {U : Module.End (ZMod 2) M} {U' : Module.End (ZMod 2) M'} {F : M →ₗ[ZMod 2] M'}
    (h : F ∘ₗ U = U' ∘ₗ F) (k : ℕ) (v : M) : F ((U ^ k) v) = (U' ^ k) (F v) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ← ih]
    exact LinearMap.congr_fun h _

/-- **Change of vertices**: an intertwiner that keeps a cycle from being torsion gives one between
any two vertices of the two systems whose composites along moves have degree zero up to
homotopy. -/
theorem exists_intertwiner_of_vertices {s : X.SpinClass} {s' : X'.SpinClass}
    (S : IsConjugationSystem f s) (S' : IsConjugationSystem f s')
    (hs : SmoothEulerStructure.conj s = s) (hs' : SmoothEulerStructure.conj s' = s')
    {P : FloerVertex X f s → Prop} {P' : FloerVertex X' f s' → Prop}
    (hmoves : ∀ (n m : FloerVertex X f s), P n → P m → ∀ Φ, IsChainMoveComposite n m Φ →
      ∃ Φ₀, n.AreHomotopic m Φ Φ₀ ∧ n.HasDegree deg m 0 Φ₀)
    (hmoves' : ∀ (n m : FloerVertex X' f s'), P' n → P' m → ∀ Φ, IsChainMoveComposite n m Φ →
      ∃ Φ₀, n.AreHomotopic m Φ Φ₀ ∧ n.HasDegree deg m 0 Φ₀)
    {n₀ : FloerVertex X f s} {n₁ : FloerVertex X' f s'} (hn₀ : P n₀) (hn₁ : P' n₁)
    {F : n₀.Chains →ₗ[ZMod 2] n₁.Chains} {k : ℚ} (hF : IsIntertwiner deg k n₀ n₁ F)
    {x : n₀.Chains} (hx : n₀.chainDifferential x = 0)
    (hnt : ∀ j : ℕ, (n₁.chainU ^ j) (F x) ∉ LinearMap.range n₁.chainDifferential)
    (hcomm : Commute n₁.chainU n₁.chainDifferential)
    {n : FloerVertex X f s} (hn : P n) {m : FloerVertex X' f s'} (hm : P' m) :
    ∃ G : n.Chains →ₗ[ZMod 2] m.Chains, IsIntertwiner deg k n m G ∧
      ∃ y, n.chainDifferential y = 0 ∧
        ∀ j : ℕ, (m.chainU ^ j) (G y) ∉ LinearMap.range m.chainDifferential := by
  obtain ⟨Φ, hΦ⟩ := S.exists_composite n n₀
  obtain ⟨Φ₀, he, h0⟩ := hmoves n n₀ hn hn₀ Φ hΦ
  obtain ⟨Θ, hΘ⟩ := S'.exists_composite n₁ m
  obtain ⟨Θ₀, he', h0'⟩ := hmoves' n₁ m hn₁ hm Θ hΘ
  obtain ⟨Ψ, hΨ⟩ := S.exists_composite n₀ n
  obtain ⟨Ω, hΩ⟩ := S'.exists_composite m n₁
  obtain ⟨-, hΨc, -, hΦΨ⟩ := S.isHomotopyInverse hΦ hΨ
  obtain ⟨-, hΩc, hΩΘ, -⟩ := S'.isHomotopyInverse hΘ hΩ
  obtain ⟨-, -, H, -, hH⟩ := (he.symm.comp_right hΨc).trans hΦΨ
  obtain ⟨-, -, H', hH'U, hH'⟩ := (he'.symm.comp_left hΩc).trans hΩΘ
  have hG := ((isIntertwiner_of_composite S hΦ he h0).comp hF
    (S.exists_isConjugationMap hs n₀)).comp (isIntertwiner_of_composite S' hΘ he' h0')
    (S'.exists_isConjugationMap hs' n₁)
  rw [zero_add, add_zero] at hG
  refine ⟨_, hG, Ψ x, ?_, fun j hj => hnt j ?_⟩
  · rw [← LinearMap.comp_apply, ← hΨc.2, LinearMap.comp_apply, hx, map_zero]
  -- the image differs from that of `x` by a boundary, and `Ω` brings it back
  obtain ⟨w, hw⟩ := hj
  have e₀ : Φ₀ (Ψ x) = x + n₀.chainDifferential (H x) := by
    have h := LinearMap.congr_fun hH x
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, LinearMap.add_apply,
      hx, map_zero, add_zero] at h
    rw [← h, add_sub_cancel]
  have hFx : n₁.chainDifferential (F x) = 0 := by
    rw [← LinearMap.comp_apply, ← hF.chainMap.2, LinearMap.comp_apply, hx, map_zero]
  have e₁ : ∀ z, n₁.chainDifferential z = 0 →
      Ω (Θ₀ z) = z + n₁.chainDifferential (H' z) := fun z hz => by
    have h := LinearMap.congr_fun hH' z
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, LinearMap.add_apply,
      hz, map_zero, add_zero] at h
    rw [← h, add_sub_cancel]
  refine ⟨Ω w - (n₁.chainU ^ j) (H' (F x)) - (n₁.chainU ^ j) (Ω (Θ₀ (F (H x)))), ?_⟩
  have hwΩ : n₁.chainDifferential (Ω w) = Ω ((m.chainU ^ j) (Θ₀ (F (Φ₀ (Ψ x))))) := by
    rw [← LinearMap.comp_apply, ← hΩc.2, LinearMap.comp_apply, hw]
    simp only [LinearMap.comp_apply]
  have hpow : ∀ v, n₁.chainDifferential ((n₁.chainU ^ j) v) =
      (n₁.chainU ^ j) (n₁.chainDifferential v) := fun v =>
    (apply_pow (F := n₁.chainDifferential) hcomm.symm.eq j v)
  rw [map_sub, map_sub, hwΩ, hpow, hpow, apply_pow hΩc.1, e₀, map_add, map_add, map_add, map_add,
    e₁ _ hFx, ← LinearMap.comp_apply (f := F), hF.chainMap.2, LinearMap.comp_apply,
    ← LinearMap.comp_apply (f := Θ₀), he'.2.1.2, LinearMap.comp_apply,
    ← LinearMap.comp_apply (f := Ω), hΩc.2, LinearMap.comp_apply, map_add]
  abel

end FloerTheory.InvolutiveCobordism
