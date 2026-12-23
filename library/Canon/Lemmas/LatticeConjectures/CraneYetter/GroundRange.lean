/-
The ground space as the range of a product of operators of the plaquettes.
-/
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.Bridge
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.GroundState
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.LoopNorm
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetFusion
import Canon.Lemmas.LatticeConjectures.WalkerWang.General.NetSelection

/-!
# The ground space as the range of a product

The plaquette operators are commuting idempotents on admissible vectors, so a product of them in
which every plaquette occurs has the ground space as its range there, in any order and in any
names and scales of the admissible configurations.

## Main definitions

* `LatticeConjectures.plaquetteMatrix`: a product of plaquette operators on admissible
  configurations, as a matrix in given names and scales.

## Main results

* `LatticeConjectures.isIdempotentElem_prod_plaquetteMatrix`: such a product is idempotent.
* `LatticeConjectures.finrank_range_toLin'_eq_finrank_groundSpace`: its rank.
-/

namespace LatticeConjectures

open FusionTheory Modular

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {Γ : CombinatorialMapB D V E F} {T : FusionTheory M}
  {b : {dir : E → D // Γ.IsBranching dir}} {P : Type*} [Fintype P]
  (L : PlaquetteCurves Γ P) (B : T.Braiding)

/-- A product of commuting idempotents on an invariant subspace keeps it and is fixed by each of
its factors there. -/
theorem list_prod_apply_mem_and_fixed {R W ι : Type*} [Semiring R] [AddCommMonoid W] [Module R W]
    [TopologicalSpace W] (f : ι → W →L[R] W) (S : Set W) (hS : ∀ i x, x ∈ S → f i x ∈ S)
    (hidem : ∀ i x, x ∈ S → f i (f i x) = f i x)
    (hcomm : ∀ i j x, x ∈ S → f i (f j x) = f j (f i x)) :
    ∀ (l : List ι) {x : W}, x ∈ S →
      (l.map f).prod x ∈ S ∧ ∀ i ∈ l, f i ((l.map f).prod x) = (l.map f).prod x
  | [], x, hx => ⟨by simpa using hx, fun i hi => (List.not_mem_nil hi).elim⟩
  | j :: l, x, hx => by
    obtain ⟨hm, hfix⟩ := list_prod_apply_mem_and_fixed f S hS hidem hcomm l hx
    simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp]
    refine ⟨hS j _ hm, fun i hi => ?_⟩
    rcases List.mem_cons.1 hi with rfl | hi
    · exact hidem i _ hm
    · rw [hcomm i j _ hm, hfix i hi]

/-- The entries of a product of plaquette operators between admissible configurations, in given
names and scales. -/
noncomputable def plaquetteMatrix {ι : Type*}
    (φ : ι ≃ {c : (x : E ⊕ V) → T.SiteBasis Γ x // ∀ v, T.IsAdmissibleAt Γ b.1 c v})
    (g : ι → ℂ) (l : List P) : Matrix ι ι ℂ :=
  Matrix.of fun γ β => g γ / g β *
    (l.map (L.plaquetteOp T B b)).prod (EuclideanSpace.single (φ β).1 1) (φ γ).1

/-- A vector that is fixed by all factors of a product is fixed by the product. -/
theorem list_prod_apply_eq_self {R W ι : Type*} [Semiring R] [AddCommMonoid W] [Module R W]
    [TopologicalSpace W] (f : ι → W →L[R] W) {x : W} :
    ∀ l : List ι, (∀ i ∈ l, f i x = x) → (l.map f).prod x = x
  | [], _ => by simp
  | j :: l, h => by
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp,
      list_prod_apply_eq_self f l fun i hi => h i (List.mem_cons_of_mem _ hi),
      h j List.mem_cons_self]

omit [Fintype P] in
/-- A product of plaquette operators takes admissible vectors to admissible vectors that are fixed
by its factors. -/
theorem prod_plaquetteOp_mem_and_fixed (l : List P)
    {x : EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)} (hx : ∀ v, T.vertexProj Γ b v x = x) :
    (∀ v, T.vertexProj Γ b v ((l.map (L.plaquetteOp T B b)).prod x) =
        (l.map (L.plaquetteOp T B b)).prod x) ∧
      ∀ p ∈ l, L.plaquetteOp T B b p ((l.map (L.plaquetteOp T B b)).prod x) =
        (l.map (L.plaquetteOp T B b)).prod x := by
  classical
  have hΓ := L.trivalent
  obtain ⟨-, -, hVB, hxy⟩ := commuting_projections_of_nets (L := L) (b := b) (B := B)
    (fun p s => loopOp_mul_admissibleProjection_eq hΓ p s)
    (fun lab _ _ hd => netOperator_mul_netOperator L lab B hΓ b hd)
    (fun p s t => netOperator_mul_eq_sum B (p₀ := p) fun _ => decide_eq_true_iff)
    fun p x => L.norm_plaquetteOp_apply_le B b p x
  exact list_prod_apply_mem_and_fixed (L.plaquetteOp T B b) {x | ∀ v, T.vertexProj Γ b v x = x}
    (fun p x hx v => by rw [← mul_apply_eq_comp, (hVB v p).eq, mul_apply_eq_comp, hx v])
    (fun p x hx => (hxy x x hx hx p).2.1) (fun p q x hx => (hxy x x hx hx p).2.2 q) l hx

omit [Fintype P] in
/-- The admissible vectors in given names and scales, with the products of plaquette operators as
the products of their matrices. -/
theorem exists_linearMap_plaquetteMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : ι ≃ {c : (x : E ⊕ V) → T.SiteBasis Γ x // ∀ v, T.IsAdmissibleAt Γ b.1 c v})
    (g : ι → ℂ) (hg : ∀ i, g i ≠ 0) :
    ∃ ψ : (ι → ℂ) →ₗ[ℂ] EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x), Function.Injective ψ ∧
      (LinearMap.range ψ : Set _) = {x | ∀ v, T.vertexProj Γ b v x = x} ∧
      ∀ (ls : List (List P)) (f : ι → ℂ),
        ψ (Matrix.toLin' (ls.map (plaquetteMatrix L B φ g)).prod f) =
          (ls.flatten.map (L.plaquetteOp T B b)).prod (ψ f) := by
  classical
  let op : P → _ := L.plaquetteOp T B b
  let S : Set (EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x)) :=
    {x | ∀ v, T.vertexProj Γ b v x = x}
  -- a vector in the names `ι` as a vector on admissible configurations
  let ψ : (ι → ℂ) →ₗ[ℂ] EuclideanSpace ℂ ((x : E ⊕ V) → T.SiteBasis Γ x) :=
    Fintype.linearCombination ℂ fun i => (g i)⁻¹ • EuclideanSpace.single (φ i).1 (1 : ℂ)
  have hψ : ∀ (f : ι → ℂ) i, ψ f (φ i).1 = (g i)⁻¹ * f i := fun f i => by
    simp [ψ, Fintype.linearCombination_apply, Pi.single_apply, Subtype.val_inj, mul_comm]
  have hψ0 : ∀ (f : ι → ℂ) c, (¬∀ v, T.IsAdmissibleAt Γ b.1 c v) → ψ f c = 0 := fun f c hc => by
    simp only [ψ, Fintype.linearCombination_apply, WithLp.ofLp_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp [show c ≠ (φ i).1 from fun h => hc (h ▸ (φ i).2)]
  have hmem : ∀ x, x ∈ S ↔ ∀ c, (¬∀ v, T.IsAdmissibleAt Γ b.1 c v) → x c = 0 := fun x => by
    change (∀ v, T.vertexProj Γ b v x = x) ↔ _
    rw [← admissibleProjection_apply_eq_iff]
    simp only [admissibleProjection, ContinuousLinearMap.coe_coe, PiLp.ext_iff]
    refine forall_congr' fun c => ?_
    by_cases hc : ∀ v, T.IsAdmissibleAt Γ b.1 c v <;> simp [Matrix.mulVec_diagonal, hc, eq_comm]
  have hrange : (LinearMap.range ψ : Set _) = S := by
    ext x
    refine ⟨fun ⟨f, hf⟩ => hf ▸ (hmem _).2 (hψ0 f), fun hx => ⟨fun i => g i * x (φ i).1, ?_⟩⟩
    ext c
    by_cases hc : ∀ v, T.IsAdmissibleAt Γ b.1 c v
    · obtain ⟨i, hi⟩ := φ.surjective ⟨c, hc⟩
      obtain rfl : (φ i).1 = c := congrArg Subtype.val hi
      rw [hψ, inv_mul_cancel_left₀ (hg i)]
    · rw [hψ0 _ c hc, (hmem x).1 hx c hc]
  have hone : ∀ l f, ψ (Matrix.toLin' (plaquetteMatrix L B φ g l) f) = (l.map op).prod (ψ f) := by
    intro l f
    have hS : (l.map op).prod (ψ f) ∈ S :=
      (prod_plaquetteOp_mem_and_fixed L B l (hrange ▸ ⟨f, rfl⟩ : ψ f ∈ S)).1
    ext c
    by_cases hc : ∀ v, T.IsAdmissibleAt Γ b.1 c v
    · obtain ⟨i, hi⟩ := φ.surjective ⟨c, hc⟩
      obtain rfl : (φ i).1 = c := congrArg Subtype.val hi
      rw [hψ, Matrix.toLin'_apply]
      simp only [ψ, Fintype.linearCombination_apply, map_sum, map_smul, WithLp.ofLp_sum,
        Finset.sum_apply, Matrix.mulVec, dotProduct, plaquetteMatrix, Matrix.of_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [op]
      field_simp [hg i, hg j]
    · rw [hψ0 _ c hc, (hmem _).1 hS c hc]
  refine ⟨ψ, fun f f' h => funext fun i => by
    simpa [hψ, hg i] using congrArg (fun x => x (φ i).1) h, hrange, fun ls f => ?_⟩
  induction ls generalizing f with
  | nil => simp
  | cons l ls ih =>
    simp only [List.map_cons, List.prod_cons, Matrix.toLin'_mul, LinearMap.comp_apply, hone,
      List.flatten_cons, List.map_append, List.prod_append, mul_apply_eq_comp, ih, op]

omit [Fintype P] in
/-- **A product of plaquette operators is idempotent** on the admissible configurations, in any
order and in any names and scales. -/
theorem isIdempotentElem_prod_plaquetteMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : ι ≃ {c : (x : E ⊕ V) → T.SiteBasis Γ x // ∀ v, T.IsAdmissibleAt Γ b.1 c v})
    (g : ι → ℂ) (hg : ∀ i, g i ≠ 0) (ls : List (List P)) :
    IsIdempotentElem (ls.map (plaquetteMatrix L B φ g)).prod := by
  obtain ⟨ψ, hψ, hrange, hall⟩ := exists_linearMap_plaquetteMatrix L B φ g hg
  refine Matrix.toLin'.injective (LinearMap.ext fun f => hψ ?_)
  rw [Matrix.toLin'_mul, LinearMap.comp_apply, hall, hall]
  exact list_prod_apply_eq_self _ _
    (prod_plaquetteOp_mem_and_fixed L B _ (hrange.subset ⟨f, rfl⟩)).2

omit [Fintype P] in
/-- A product of plaquette operators that meets every plaquette has, on the admissible
configurations, the dimension of the ground space as rank. -/
theorem finrank_range_toLin'_eq_finrank_groundSpace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : ι ≃ {c : (x : E ⊕ V) → T.SiteBasis Γ x // ∀ v, T.IsAdmissibleAt Γ b.1 c v})
    (g : ι → ℂ) (hg : ∀ i, g i ≠ 0) (ls : List (List P)) (hls : ∀ p, ∃ l ∈ ls, p ∈ l) :
    Module.finrank ℂ (LinearMap.range (Matrix.toLin' (ls.map (plaquetteMatrix L B φ g)).prod)) =
      Module.finrank ℂ (L.groundSpace T B b) := by
  obtain ⟨ψ, hψ, hrange, hall⟩ := exists_linearMap_plaquetteMatrix L B φ g hg
  rw [(Submodule.equivMapOfInjective ψ hψ (LinearMap.range (Matrix.toLin' _))).finrank_eq]
  suffices h : (LinearMap.range (Matrix.toLin' (ls.map (plaquetteMatrix L B φ g)).prod)).map ψ =
      L.groundSpace T B b by rw [h]
  ext x
  simp only [PlaquetteCurves.groundSpace, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero, ContinuousLinearMap.coe_coe]
  constructor
  · rintro ⟨_, ⟨f, rfl⟩, rfl⟩
    rw [hall]
    have h := prod_plaquetteOp_mem_and_fixed L B ls.flatten (hrange.subset ⟨f, rfl⟩)
    refine ⟨h.1, fun p => h.2 p ?_⟩
    obtain ⟨l, hl, hp⟩ := hls p
    exact List.mem_flatten.2 ⟨l, hl, hp⟩
  · rintro ⟨hx, hfix⟩
    obtain ⟨f, rfl⟩ : x ∈ (LinearMap.range ψ : Set _) := hrange ▸ hx
    refine ⟨_, ⟨f, rfl⟩, ?_⟩
    rw [hall]
    exact list_prod_apply_eq_self _ _ fun p _ => hfix p

end LatticeConjectures
