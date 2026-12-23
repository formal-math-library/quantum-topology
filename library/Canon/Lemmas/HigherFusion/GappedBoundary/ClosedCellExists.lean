import Canon.Lemmas.Bordism.Higher.FramedMappingFamily
import Canon.Lemmas.Bordism.Higher.StructuredBoxBordism
import Canon.Lemmas.Checks.FactorizationHomology.FramedManifold
import Canon.Lemmas.Checks.HigherBord.Submersion
import Canon.Lemmas.HigherFusion.GappedBoundary.ClosedCellFibre

/-!
# Every closed framed manifold is a closed cell

A nonempty closed manifold of dimension `k ≤ n` with a framing of its tangent bundle stabilised to
rank `n` embeds, times an interval in each of the last `n - k` directions, as a closed cell of the
`n`-framed bordisms.

## Main results

* `HigherFusion.exists_vertex_of_framing`: closed framed submanifolds are framed bordisms.
* `HigherFusion.exists_isClosedCell`: closed framed manifolds are closed cells.
-/

open CategoryTheory Simplicial Opposite Bundle Set Function Topology HigherCat HigherBord
open scoped Manifold ContDiff

noncomputable section

namespace HigherFusion

variable {n k : ℕ} {K : Fin n → SimplexCategory}

/-- A closed framed submanifold of `ℝ^r × ℝ^n`, bounded in `ℝ^r` and submersive over the intervals,
is a framed bordism in their box. -/
theorem exists_vertex_of_framing (I : ∀ i : Fin n, IntSimplex (K i).len 0) {r : ℕ}
    {S : Set ((Fin r → ℝ) × (Fin n → ℝ))} (hS : IsClosed S) (hS' : IsSubmanifold n S)
    (hb : Bornology.IsBounded (Prod.fst '' S))
    (hcut : ∀ i j, ∀ y ∈ S, (I i).a j (ExtSimplex.vertex 0) ≤ y.2 i →
      y.2 i ≤ (I i).b j (ExtSimplex.vertex 0) → IsSubmersiveOnAt n S
        ((LinearMap.pi fun m : {m : Fin n // i ≤ m} => LinearMap.proj (m : Fin n)) ∘ₗ
          LinearMap.snd ℝ (Fin r → ℝ) (Fin n → ℝ)) ⊤ y)
    {ψ : ∀ y : S, tangentSpace S (y : (Fin r → ℝ) × (Fin n → ℝ)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)}
    (hψ : Continuous fun p : {p : S × ((Fin r → ℝ) × (Fin n → ℝ)) //
      p.2 ∈ tangentSpace S (p.1 : (Fin r → ℝ) × (Fin n → ℝ))} => ψ p.1.1 ⟨p.1.2, p.2⟩) :
    ∃ q : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌, q.1.1 = I ∧
      q.1.2 0 = {z | ∃ (y : S) (u : tangentSpace S (y : (Fin r → ℝ) × (Fin n → ℝ))),
        (∀ i, (I i).a 0 (ExtSimplex.vertex 0) < y.1.2 i ∧
          y.1.2 i < (I i).b (Fin.last _) (ExtSimplex.vertex 0)) ∧
        z = ((Total.toInf (y.1.1, y.1.2, ExtSimplex.vertex 0), extendZeroProd r n u),
          ⟨PUnit.unit, ψ y u⟩)} := by
  let v : ExtSimplex 0 := ExtSimplex.vertex 0
  let U : Set ((Fin r → ℝ) × (Fin n → ℝ)) :=
    {y | ∀ i, (I i).a 0 v < y.2 i ∧ y.2 i < (I i).b (Fin.last _) v}
  have hU : IsOpen U := by
    simp only [U, ofPred_forall, ofPred_and]
    exact isOpen_iInter_of_finite fun i => (isOpen_lt continuous_const (by fun_prop)).inter
      (isOpen_lt (by fun_prop) continuous_const)
  obtain ⟨τ, hτI, hτM⟩ := PBordSimplex.exists_of_isSubmanifold (n := n) I (S ∩ U)
    (fun y hy => hy.2) (hb.subset (image_mono inter_subset_left))
    (fun y hy hy' => ⟨hS.closure_subset_iff.2 inter_subset_left hy, hy'⟩)
    (fun y hy => by
      obtain ⟨c, G, hc, hG⟩ := hS' y hy.1
      exact ⟨c, G, hc, hG.inter_open hU hy.2⟩)
    fun i j y hy h1 h2 => (hcut i j y hy.1 h1 h2).inter_open hU hy.2
  let N : Set ((Fin r → ℝ) × (Fin n → ℝ)) := S ∩ U
  let θ : ∀ y : N, tangentSpace N (y : (Fin r → ℝ) × (Fin n → ℝ)) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    fun y => (LinearEquiv.ofEq _ _ (tangentSpace_inter_of_isOpen hU y.2.2)).trans (ψ ⟨y, y.2.1⟩)
  have hθ' : ∀ (y : N) u (hu : u ∈ tangentSpace N (y : (Fin r → ℝ) × (Fin n → ℝ))),
      θ y ⟨u, hu⟩ = ψ ⟨y, y.2.1⟩ ⟨u, tangentSpace_inter_of_isOpen hU y.2.2 ▸ hu⟩ :=
    fun y u hu => rfl
  have hθ : Continuous fun p : {p : N × ((Fin r → ℝ) × (Fin n → ℝ)) //
      p.2 ∈ tangentSpace N (p.1 : (Fin r → ℝ) × (Fin n → ℝ))} => θ p.1.1 ⟨p.1.2, p.2⟩ := by
    have hc : Continuous fun p : {p : N × ((Fin r → ℝ) × (Fin n → ℝ)) //
        p.2 ∈ tangentSpace N (p.1 : (Fin r → ℝ) × (Fin n → ℝ))} =>
        (⟨(⟨p.1.1, p.1.1.2.1⟩, p.1.2), tangentSpace_inter_of_isOpen hU p.1.1.2.2 ▸ p.2⟩ :
          {p : S × ((Fin r → ℝ) × (Fin n → ℝ)) // p.2 ∈ tangentSpace S
            (p.1 : (Fin r → ℝ) × (Fin n → ℝ))}) :=
      Continuous.subtype_mk (((continuous_subtype_val.comp (continuous_fst.comp
        continuous_subtype_val)).subtype_mk _).prodMk
          (continuous_snd.comp continuous_subtype_val)) _
    refine (hψ.comp hc).congr fun p => ?_
    exact (hθ' p.1.1 p.1.2 p.2).symm
  obtain ⟨σ, hσ, hσt⟩ := τ.exists_strSimplex_of_continuous (M := N)
    (F := EuclideanSpace ℝ (Fin n)) (E := Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n)))
    hτM (fun _ => PUnit.unit) continuous_const θ
    ((Bundle.Trivial.isInducing_toProd PUnit.{1} (EuclideanSpace ℝ (Fin n))).continuous_iff.2
      (continuous_const.prodMk hθ))
  have hM : σ.M = {x | (x.1, x.2.1) ∈ N} := (congrArg PBordSimplex.M hσ).trans hτM
  refine ⟨⟨(I, fun _ => σ.graphInf), ⟨r, fun _ => ⟨σ, (congrArg PBordSimplex.I hσ).trans hτI,
    rfl⟩⟩, Subsingleton.pairwise⟩, rfl, ?_⟩
  ext z
  constructor
  · rintro ⟨⟨⟨y, u⟩, hy, hu⟩, rfl⟩
    have hy' : (y.1, y.2.1) ∈ N := (Set.ext_iff.1 hM y).1 hy
    have hu' : u ∈ tangentSpace N (y.1, y.2.1) :=
      σ.toPBordSimplex.verticalSpace_eq_tangentSpace hM hy ▸ hu
    obtain ⟨a, t, s⟩ := y
    obtain rfl : s = v := Subsingleton.elim _ _
    have h1 := (hσt ⟨(_, u), hy, hu⟩ hy' hu').trans
      (congrArg (TotalSpace.mk PUnit.unit) (hθ' ⟨_, hy'⟩ u hu'))
    exact ⟨⟨_, hy'.1⟩, ⟨u, tangentSpace_inter_of_isOpen hU hy'.2 ▸ hu'⟩, hy'.2, Prod.ext rfl h1⟩
  · rintro ⟨⟨y, hy⟩, ⟨u, hu⟩, hyU, rfl⟩
    have hyN : y ∈ N := ⟨hy, hyU⟩
    have hy' : (y.1, y.2, v) ∈ σ.M := (Set.ext_iff.1 hM _).2 hyN
    have hu' : u ∈ tangentSpace N (y.1, y.2) := (tangentSpace_inter_of_isOpen hU hyU).symm ▸ hu
    have hu'' : u ∈ verticalSpace σ.M (y.1, y.2, v) :=
      (σ.toPBordSimplex.verticalSpace_eq_tangentSpace hM hy').symm ▸ hu'
    have h1 := (hσt ⟨((y.1, y.2, v), u), hy', hu''⟩ hyN hu').trans
      (congrArg (TotalSpace.mk PUnit.unit) (hθ' ⟨y, hyN⟩ u hu'))
    exact ⟨⟨((y.1, y.2, v), u), hy', hu''⟩, Prod.ext rfl h1⟩

/-- The point with the last coordinates `t` and all of the first `k` coordinates equal to `c`. -/
def withFirst (k : ℕ) (c : ℝ) (t : {i : Fin n // k ≤ (i : ℕ)} → ℝ) (i : Fin n) : ℝ :=
  if h : k ≤ (i : ℕ) then t ⟨i, h⟩ else c

section Product

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin k)) M] {r : ℕ}
  {e : M → Fin r → ℝ}

/-- The product of an embedded manifold with the last directions. -/
def thickened (n k : ℕ) (e : M → Fin r → ℝ) (p : M × ({i : Fin n // k ≤ (i : ℕ)} → ℝ)) :
    (Fin r → ℝ) × (Fin n → ℝ) :=
  (e p.1, withFirst k (1 / 2) p.2)

/-- The linear part of the last coordinates. -/
theorem exists_clm_withFirst (n k : ℕ) :
    ∃ L : ({i : Fin n // k ≤ (i : ℕ)} → ℝ) →L[ℝ] (Fin n → ℝ), (∀ t, L t = withFirst k 0 t) ∧
      ∀ c t, withFirst k c t = withFirst k c 0 + L t := by
  refine ⟨ContinuousLinearMap.pi fun i => if h : k ≤ (i : ℕ) then ContinuousLinearMap.proj ⟨i, h⟩
    else 0, fun t => funext fun i => ?_, fun c t => funext fun i => ?_⟩ <;>
  by_cases h : k ≤ (i : ℕ) <;> simp [withFirst, h]

/-- The product is smooth, and its differential is the product of the differentials. -/
theorem contMDiff_thickened (he : ContMDiff (𝓡 k) 𝓘(ℝ, Fin r → ℝ) ∞ e) :
    ContMDiff ((𝓡 k).prod 𝓘(ℝ, {i : Fin n // k ≤ (i : ℕ)} → ℝ))
        𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞ (thickened n k e) ∧
      ∀ x s (u : TangentSpace (𝓡 k) x) (w : {i : Fin n // k ≤ (i : ℕ)} → ℝ),
        mfderiv ((𝓡 k).prod 𝓘(ℝ, {i : Fin n // k ≤ (i : ℕ)} → ℝ))
          𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) (thickened n k e) (x, s) (u, w) =
          (mfderiv (𝓡 k) 𝓘(ℝ, Fin r → ℝ) e x u, withFirst k 0 w) := by
  obtain ⟨L, hL, hL'⟩ := exists_clm_withFirst n k
  have h0 : ∀ s, HasFDerivAt (withFirst (n := n) k (1 / 2)) L s := fun s => by
    rw [funext (hL' (1 / 2))]
    exact L.hasFDerivAt.const_add _
  have h0' : ContDiff ℝ ∞ (withFirst (n := n) k (1 / 2)) := by
    rw [funext (hL' (1 / 2))]
    exact contDiff_const.add L.contDiff
  refine ⟨(he.comp contMDiff_fst).prodMk_space (h0'.contMDiff.comp contMDiff_snd),
    fun x s u w => ?_⟩
  have h1 := ((he x).mdifferentiableAt (by simp)).hasMFDerivAt.comp (x, s)
    (hasMFDerivAt_fst (I := 𝓡 k) (I' := 𝓘(ℝ, {i : Fin n // k ≤ (i : ℕ)} → ℝ)) (x, s))
  have h2 := (h0 s).hasMFDerivAt.comp (x, s)
    (hasMFDerivAt_snd (I := 𝓡 k) (I' := 𝓘(ℝ, {i : Fin n // k ≤ (i : ℕ)} → ℝ)) (x, s))
  have h3 := (show HasMFDerivAt ((𝓡 k).prod 𝓘(ℝ, {i : Fin n // k ≤ (i : ℕ)} → ℝ))
    𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) (thickened n k e) (x, s) _
    from ⟨h1.1.prodMk h2.1, h1.2.prodMk h2.2⟩).mfderiv
  rw [h3, ← hL]
  rfl

/-- The product is a closed embedding with injective differentials. -/
theorem isClosedEmbedding_thickened [CompactSpace M] (he : ContMDiff (𝓡 k) 𝓘(ℝ, Fin r → ℝ) ∞ e)
    (hei : Function.Injective e) (hed : ∀ x, Injective (mfderiv (𝓡 k) 𝓘(ℝ, Fin r → ℝ) e x)) :
    IsClosedEmbedding (thickened n k e) ∧
      ∀ p, Injective (mfderiv ((𝓡 k).prod 𝓘(ℝ, {i : Fin n // k ≤ (i : ℕ)} → ℝ))
        𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) (thickened n k e) p) := by
  obtain ⟨hE, hEd⟩ := contMDiff_thickened (n := n) he
  constructor
  · refine .of_continuous_injective_isClosedMap hE.continuous
      (fun p p' h => Prod.ext (hei (congrArg Prod.fst h)) (funext fun i => by
        have h1 := congrFun (congrArg Prod.snd h) i.1
        simpa [thickened, withFirst, i.2] using h1)) ?_
    let ρ : (Fin r → ℝ) × (Fin n → ℝ) → {i : Fin n // k ≤ (i : ℕ)} → ℝ := fun y i => y.2 i.1
    have hρ : ρ ∘ thickened n k e = Prod.snd := funext fun p => funext fun i => by
      simp [ρ, thickened, withFirst, i.2]
    refine (isProperMap_of_comp_of_t2 hE.continuous (by fun_prop : Continuous ρ) ?_).isClosedMap
    rw [hρ]
    exact isProperMap_snd_of_compactSpace
  · rintro ⟨x, s⟩ ⟨u, w⟩ ⟨u', w'⟩ h
    have h' := (hEd x s u w).symm.trans (h.trans (hEd x s u' w'))
    refine Prod.ext (hed x (congrArg Prod.fst h')) (funext fun i => ?_)
    have h1 := congrFun (congrArg Prod.snd h') i.1
    simpa [withFirst, i.2] using h1

/-- A framing of the tangent bundle plus a trivial bundle is a framing of the product with a vector
space. -/
theorem isHomeomorph_framing_prod [IsManifold (𝓡 k) ∞ M] {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {φ : ∀ x : M, (TangentSpace (𝓡 k) x × V) ≃ₗ[ℝ] W}
    (hφ : IsHomeomorph fun p : TangentBundle (𝓡 k) M × V => (p.1.1, φ p.1.1 (p.1.2, p.2))) :
    IsHomeomorph fun p : TangentBundle ((𝓡 k).prod 𝓘(ℝ, V)) (M × V) =>
      ((p.1, φ p.1.1 p.2) : (M × V) × W) := by
  let A : TangentBundle ((𝓡 k).prod 𝓘(ℝ, V)) (M × V) ≃ₜ
      TangentBundle (𝓡 k) M × TangentBundle 𝓘(ℝ, V) V :=
    { equivTangentBundleProd (𝓡 k) M 𝓘(ℝ, V) V with
      continuous_toFun := (contMDiff_equivTangentBundleProd (n := 0)).continuous
      continuous_invFun := (contMDiff_equivTangentBundleProd_symm (n := 0)).continuous }
  let B : TangentBundle 𝓘(ℝ, V) V ≃ₜ V × V := tangentBundleModelSpaceHomeomorph 𝓘(ℝ, V)
  let C : TangentBundle (𝓡 k) M × TangentBundle 𝓘(ℝ, V) V ≃ₜ (TangentBundle (𝓡 k) M × V) × V :=
    ((Homeomorph.refl _).prodCongr (B.trans (Homeomorph.prodComm V V))).trans
      (Homeomorph.prodAssoc _ _ _).symm
  let D : (M × W) × V ≃ₜ (M × V) × W :=
    { toFun := fun p => ((p.1.1, p.2), p.1.2)
      invFun := fun p => ((p.1.1, p.2), p.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact (A.trans (C.trans (((hφ.homeomorph _).prodCongr (Homeomorph.refl V)).trans D))).isHomeomorph

end Product

/-- **Closed framed manifolds are closed cells.** Let `M` be a nonempty closed manifold of dimension
`k ≤ n` with a framing `φ` of its tangent bundle stabilised to rank `n`. Then `M`, in some embedding
`e`, times an interval in each of the last directions is a closed cell, with the framing `φ`. -/
theorem exists_isClosedCell (hkn : k ≤ n) (hK : ∀ i, (K i).len = if (i : ℕ) < k then 1 else 0)
    (M : Unoriented.BordismB.ClosedManifold k) [Nonempty M.carrier]
    {φ : ∀ x : M.carrier, (TangentSpace (𝓡 k) x × ({i : Fin n // k ≤ (i : ℕ)} → ℝ)) ≃ₗ[ℝ]
      EuclideanSpace ℝ (Fin n)}
    (hφ : IsHomeomorph fun p : TangentBundle (𝓡 k) M.carrier × ({i : Fin n // k ≤ (i : ℕ)} → ℝ) =>
      (p.1.1, φ p.1.1 (p.1.2, p.2))) :
    ∃ (q : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌) (r : ℕ)
      (e : M.carrier → Fin r → ℝ), IsClosedCell k q ∧
      ContMDiff (𝓡 k) 𝓘(ℝ, Fin r → ℝ) ∞ e ∧ Function.Injective e ∧
      (∀ x, Injective (mfderiv (𝓡 k) 𝓘(ℝ, Fin r → ℝ) e x)) ∧
      q.1.2 0 = {z | ∃ (x : M.carrier) (t : {i : Fin n // k ≤ (i : ℕ)} → ℝ)
        (u : TangentSpace (𝓡 k) x) (w : {i : Fin n // k ≤ (i : ℕ)} → ℝ),
        (∀ i, 0 < t i ∧ t i < 1 / 4) ∧
        z = ((Total.toInf (e x, withFirst k (1 / 2) t, ExtSimplex.vertex 0),
          extendZeroProd r n (mfderiv (𝓡 k) 𝓘(ℝ, Fin r → ℝ) e x u, withFirst k 0 w)),
          ⟨PUnit.unit, φ x (u, w)⟩)} := by
  obtain ⟨r, e₀, he₀, hemb₀, hd₀⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 k)
    (M := M.carrier)
  let Λ : EuclideanSpace ℝ (Fin r) ≃L[ℝ] (Fin r → ℝ) := EuclideanSpace.equiv (Fin r) ℝ
  let e : M.carrier → Fin r → ℝ := fun x => Λ (e₀ x)
  have he : ContMDiff (𝓡 k) 𝓘(ℝ, Fin r → ℝ) ∞ e :=
    (Λ : EuclideanSpace ℝ (Fin r) →L[ℝ] (Fin r → ℝ)).contMDiff.comp he₀
  have hei : Function.Injective e := Λ.injective.comp hemb₀.injective
  have hed : ∀ x, Injective (mfderiv (𝓡 k) 𝓘(ℝ, Fin r → ℝ) e x) := fun x =>
    (Checks.WhitneyEmbedding.injOn_comp_and_injective_mfderiv
      (Λ : EuclideanSpace ℝ (Fin r) →L[ℝ] (Fin r → ℝ)) he₀ hemb₀.injective.injOn (fun x _ => hd₀ x)
        (fun _ _ h => Λ.map_eq_zero_iff.1 h) fun _ _ h => Λ.map_eq_zero_iff.1 h).2 x (mem_univ x)
  obtain ⟨hE, hEd⟩ := contMDiff_thickened (n := n) he
  obtain ⟨hEc, hEdi⟩ := isClosedEmbedding_thickened (n := n) he hei hed
  obtain ⟨ψ, hψ, hψφ⟩ := FactorizationHomology.Checks.exists_framing_range
    (φ := fun p : M.carrier × ({i : Fin n // k ≤ (i : ℕ)} → ℝ) => φ p.1) hE hEc hEdi
    (isHomeomorph_framing_prod hφ)
  have hfin : Module.finrank ℝ
      (EuclideanSpace ℝ (Fin k) × ({i : Fin n // k ≤ (i : ℕ)} → ℝ)) = n := by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_fintype_fun_eq_card,
      add_comm, card_lastDirections hkn]
  let v : ExtSimplex 0 := ExtSimplex.vertex 0
  let I : ∀ i : Fin n, IntSimplex (K i).len 0 := fun _ => PBordFrGamma.constIntervals 0
  have hI : ∀ i : Fin n, k ≤ (i : ℕ) → (I i).a 0 v = 0 ∧ (I i).b (Fin.last _) v = 1 / 4 :=
    fun i hi => by
      have h1 : Fin.last (K i).len = 0 := Fin.ext (by simp [hK i, not_lt.2 hi])
      simp [I, PBordFrGamma.constIntervals, h1]
  have hI' : ∀ i : Fin n, (i : ℕ) < k →
      (I i).a 0 v = 0 ∧ (I i).b 0 v = 1 / 4 ∧ (I i).a (Fin.last _) v = 3 / 4 ∧
        (I i).b (Fin.last _) v = 1 := fun i hi => by
      have h1 : ¬ Fin.last (K i).len = 0 := fun h => by
        have := congrArg Fin.val h
        simp [hK i, hi] at this
      simp [I, PBordFrGamma.constIntervals, h1]
  have hS := isSubmanifold_range_of_isClosedEmbedding hE hEc hEdi
  rw [hfin] at hS
  have hcut : ∀ i j, ∀ y ∈ range (thickened n k e), (I i).a j v ≤ y.2 i → y.2 i ≤ (I i).b j v →
      IsSubmersiveOnAt n (range (thickened n k e))
        ((LinearMap.pi fun m : {m : Fin n // i ≤ m} => LinearMap.proj (m : Fin n)) ∘ₗ
          LinearMap.snd ℝ (Fin r → ℝ) (Fin n → ℝ)) ⊤ y := by
    rintro i j _ ⟨⟨x, s⟩, rfl⟩ h1 h2
    have hki : k ≤ (i : ℕ) := by
      by_contra hi
      have h3 : (thickened n k e (x, s)).2 i = 1 / 2 := dif_neg hi
      rw [h3] at h1 h2
      simp only [I, PBordFrGamma.constIntervals] at h1 h2
      by_cases hj : j = 0
      · rw [if_pos hj] at h2
        norm_num at h2
      · rw [if_neg hj] at h1
        norm_num at h1
    have h3 := (Checks.isSubmersiveOnAt_range_iff hE hEc hEdi (x, s)
      ((LinearMap.pi fun m : {m : Fin n // i ≤ m} => LinearMap.proj (m : Fin n)) ∘ₗ
        LinearMap.snd ℝ (Fin r → ℝ) (Fin n → ℝ)) ⊤).2 ⟨fun _ => Submodule.mem_top, fun w _ => by
          let w' : {i : Fin n // k ≤ (i : ℕ)} → ℝ := fun m => if h : i ≤ m.1 then w ⟨m.1, h⟩ else 0
          refine ⟨((0 : EuclideanSpace ℝ (Fin k)), w'), funext fun m => ?_⟩
          have hm : k ≤ (m.1 : ℕ) := hki.trans m.2
          refine (congrFun (congrArg Prod.snd (hEd x s 0 w')) m.1).trans ?_
          exact (dif_pos hm).trans (dif_pos m.2)⟩
    rwa [hfin] at h3
  obtain ⟨q, hqI, hq⟩ := exists_vertex_of_framing I hEc.isClosed_range hS
    ((isCompact_range he.continuous).isBounded.subset (by
      rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
      exact mem_range_self p.1)) hcut (ψ := ψ) (continuous_snd.comp hψ.continuous)
  have hgr : q.1.2 0 = {z | ∃ (x : M.carrier) (t : {i : Fin n // k ≤ (i : ℕ)} → ℝ)
        (u : TangentSpace (𝓡 k) x) (w : {i : Fin n // k ≤ (i : ℕ)} → ℝ),
        (∀ i, 0 < t i ∧ t i < 1 / 4) ∧
        z = ((Total.toInf (e x, withFirst k (1 / 2) t, ExtSimplex.vertex 0),
          extendZeroProd r n (mfderiv (𝓡 k) 𝓘(ℝ, Fin r → ℝ) e x u, withFirst k 0 w)),
          ⟨PUnit.unit, φ x (u, w)⟩)} := by
    rw [hq]
    ext z
    constructor
    · rintro ⟨⟨_, ⟨x, s⟩, rfl⟩, u, hU, rfl⟩
      let w₁ := ψ ⟨thickened n k e (x, s), mem_range_self _⟩ u
      have h1 := ((congrArg Subtype.val ((ψ ⟨thickened n k e (x, s),
        mem_range_self _⟩).symm_apply_apply u)).symm.trans (hψφ (x, s) w₁)).trans
          (hEd x s ((φ x).symm w₁).1 ((φ x).symm w₁).2)
      refine ⟨x, s, ((φ x).symm w₁).1, ((φ x).symm w₁).2, fun i => ?_, Prod.ext (Prod.ext rfl
        (congrArg (extendZeroProd r n) h1)) (congrArg (TotalSpace.mk PUnit.unit)
          ((φ x).apply_symm_apply w₁).symm)⟩
      have h2 := hU i.1
      rw [(hI i.1 i.2).1, (hI i.1 i.2).2] at h2
      rwa [show (thickened n k e (x, s)).2 i.1 = s i from dif_pos i.2] at h2
    · rintro ⟨x, t, u, w, ht, rfl⟩
      have h1 := (hψφ (x, t) (φ x (u, w))).trans ((congrArg (mfderiv ((𝓡 k).prod
        𝓘(ℝ, {i : Fin n // k ≤ (i : ℕ)} → ℝ)) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) (thickened n k e)
          (x, t)) ((φ x).symm_apply_apply (u, w))).trans (hEd x t u w))
      refine ⟨⟨thickened n k e (x, t), mem_range_self _⟩, (ψ ⟨thickened n k e (x, t),
        mem_range_self _⟩).symm (φ x (u, w)), fun i => ?_, Prod.ext (Prod.ext rfl
          (congrArg (extendZeroProd r n) h1.symm)) (congrArg (TotalSpace.mk PUnit.unit)
            ((ψ ⟨thickened n k e (x, t), mem_range_self _⟩).apply_symm_apply _).symm)⟩
      by_cases hi : k ≤ (i : ℕ)
      · rw [(hI i hi).1, (hI i hi).2, show (thickened n k e (x, t)).2 i = t ⟨i, hi⟩ from dif_pos hi]
        exact ht _
      · obtain ⟨h1, -, -, h2⟩ := hI' i (not_le.1 hi)
        rw [h1, h2, show (thickened n k e (x, t)).2 i = 1 / 2 from dif_neg hi]
        norm_num
  refine ⟨q, r, e, ⟨hkn, hK, ?_, ?_⟩, he, hei, hed, hgr⟩
  · obtain ⟨x⟩ := ‹Nonempty M.carrier›
    rw [hgr]
    exact ⟨_, x, fun _ => 1 / 8, 0, 0, fun _ => by norm_num, rfl⟩
  · intro z hz i hi
    rw [hgr] at hz
    obtain ⟨x, t, u, w, ht, rfl⟩ := hz
    obtain ⟨-, h1, h2, -⟩ := hI' i hi
    rw [hqI]
    show (I i).b 0 v < withFirst k (1 / 2) t i ∧ withFirst k (1 / 2) t i < (I i).a (Fin.last _) v
    rw [h1, h2, withFirst, dif_neg (not_le.2 hi)]
    norm_num

end HigherFusion
