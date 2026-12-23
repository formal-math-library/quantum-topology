/-
Markings of framed bordisms by embeddings of a closed framed manifold.
-/
import Canon.Lemmas.Bordism.Higher.ClosedVertices
import Canon.Lemmas.Bordism.Higher.EmbeddingUnique
import Canon.Lemmas.Bordism.Higher.FramedMappingFamily
import Canon.PrTensor.FramedFieldTheory

/-!
# Embeddings of a closed framed manifold and the bordisms that they mark

An embedding of a closed framed manifold in some `ℝ^r × ℝ^n` lies between two intervals in each
direction, so it marks a vertex of the framed bordisms. Two markings of one vertex differ by one
diffeomorphism, and that diffeomorphism preserves the framing.

## Main results

* `FurtherTheory.FramedMarking.exists_isMarking_of_embedding`: every embedding marks a vertex.
* `FurtherTheory.FramedMarking.exists_isMarking_range_ne`: a manifold is marked by embeddings with
  different images.
* `FurtherTheory.FramedMarking.existsUnique_diffeomorph_of_isMarking`: two markings of one vertex
  differ by exactly one diffeomorphism, and it carries the framing to itself.
-/

open Bundle Set Function CategoryTheory Opposite Simplicial HigherBord
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory.FramedMarking

variable {n : ℕ} [NeZero n] {M : Type} [TopologicalSpace M] [T2Space M]
  [SecondCountableTopology M] [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [CompactSpace M] [BoundarylessManifold (𝓡∂ n) M]
  {F : (x : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace (𝓡∂ n) x}

/-- An embedding of a closed manifold with a continuous framing marks some vertex of the framed
bordisms that is that manifold. -/
theorem exists_isMarking_of_embedding {K : Fin n → SimplexCategory} (hK : K = fun _ => ⦋1⦌)
    (hF : Continuous fun q : M × EuclideanSpace ℝ (Fin n) =>
      (⟨q.1, F q.1 q.2⟩ : TangentBundle (𝓡∂ n) M))
    {r : ℕ} {j : M → (Fin r → ℝ) × (Fin n → ℝ)}
    (hj : ContMDiff (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞ j) (hinj : Function.Injective j)
    (hd : ∀ x, Function.Injective (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j x)) :
    ∃ p : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌,
      PBordFrGamma.IsClosedFramedManifold p M F ∧ PBordFrGamma.IsMarking p M F j := by
  subst hK
  obtain ⟨C, hC⟩ := (isCompact_range hj.continuous).isBounded.exists_norm_le
  let B : ℝ := |C| + 1
  have hB : (1 : ℝ) ≤ B := le_add_of_nonneg_left (abs_nonneg C)
  let I : ∀ _ : Fin n, IntSimplex 1 0 := fun _ =>
    IntSimplex.constPair 0 (-B - 1) (-B) B (B + 1) (by linarith) (by linarith) (by linarith)
      (by linarith)
  have hlt : ∀ x i, |(j x).2 i| < B := fun x i =>
    calc |(j x).2 i| ≤ ‖(j x).2‖ := norm_le_pi_norm (f := (j x).2) i
      _ ≤ ‖j x‖ := norm_snd_le _
      _ ≤ C := hC _ ⟨x, rfl⟩
      _ < B := lt_of_le_of_lt (le_abs_self C) (lt_add_one |C|)
  have hbtw : ∀ (s : ExtSimplex 0) (x : M) (i : Fin n),
      (I i).b 0 s < (j x).2 i ∧ (j x).2 i < (I i).a (Fin.last 1) s := fun s x i => by
    simpa [I, IntSimplex.constPair] using abs_lt.1 (hlt x i)
  obtain ⟨p, hI, hG⟩ := exists_tuple_familyGraph hF I (fun _ : Fin 0 → ℝ => j)
    (hj.comp contMDiff_snd) (fun _ => hinj) (fun _ => hd)
    (((isCompact_range (continuous_fst.comp hj.continuous)).isBounded).subset (by
      rintro _ ⟨q, rfl⟩
      exact ⟨q.2, rfl⟩))
    fun _ x i => hbtw _ x i
  refine ⟨p, isClosedFramedManifold_of_familyGraph hF hj hinj hd (fun x i => hI ▸ hbtw _ x i) hG,
    hj, hinj, hd, ?_, fun x v => ?_⟩
  · rw [hG, support_familyGraph]
    ext y
    constructor
    · rintro ⟨⟨t, x⟩, rfl⟩
      exact ⟨x, congrArg (fun s => Total.toInf ((j x).1, (j x).2, s))
        (ExtSimplex.eq_vertex_zero (timePoint t)).symm⟩
    · rintro ⟨x, rfl⟩
      exact ⟨(0, x), congrArg (fun s => Total.toInf ((j x).1, (j x).2, s))
        (ExtSimplex.eq_vertex_zero (timePoint _))⟩
  · rw [hG]
    refine ⟨((0, x), v), ?_⟩
    show (((familyPoint (fun _ : Fin 0 → ℝ => j) (0, x)).toInf, _), _) = _
    rw [familyPoint, ExtSimplex.eq_vertex_zero (timePoint _)]
    rfl

/-- A nonempty closed manifold with a continuous framing is marked in two vertices by embeddings
with different images. -/
theorem exists_isMarking_range_ne [Nonempty M] {K : Fin n → SimplexCategory}
    (hK : K = fun _ => ⦋1⦌)
    (hF : Continuous fun q : M × EuclideanSpace ℝ (Fin n) =>
      (⟨q.1, F q.1 q.2⟩ : TangentBundle (𝓡∂ n) M)) :
    ∃ (r : ℕ) (p p' : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌)
      (j j' : M → (Fin r → ℝ) × (Fin n → ℝ)),
      (PBordFrGamma.IsClosedFramedManifold p M F ∧ PBordFrGamma.IsMarking p M F j) ∧
      (PBordFrGamma.IsClosedFramedManifold p' M F ∧ PBordFrGamma.IsMarking p' M F j') ∧
      (range fun x => extendZeroProd r n (j x)) ≠ range fun x => extendZeroProd r n (j' x) := by
  obtain ⟨p₀, hp₀⟩ := PBordFrGamma.exists_isClosedFramedManifold (K := K) (F := F)
    (fun i => congrArg SimplexCategory.len (congrFun hK i)) hF
  obtain ⟨-, -, r, j, hj, hinj, hd, -⟩ := hp₀
  let c : (Fin r → ℝ) × (Fin n → ℝ) := (0, fun _ => 1)
  have hd' : ∀ x, Function.Injective (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ))
      (fun x => j x + c) x) := fun x => by
    have h : HasMFDerivAt 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ))
        (fun y => y + c) (j x) (ContinuousLinearMap.id ℝ _) :=
      ((hasFDerivAt_id (j x)).add_const c).hasMFDerivAt
    have h' := h.comp x (hj.mdifferentiableAt (by simp)).hasMFDerivAt
    rw [show (fun x => j x + c) = (fun y => y + c) ∘ j from rfl, h'.mfderiv]
    exact hd x
  obtain ⟨p, hp, hm⟩ := exists_isMarking_of_embedding hK hF hj hinj hd
  obtain ⟨p', hp', hm'⟩ := exists_isMarking_of_embedding hK hF (hj.add contMDiff_const)
    (fun x y h => hinj (add_right_cancel h)) hd'
  refine ⟨r, p, p', j, fun x => j x + c, ⟨hp, hm⟩, ⟨hp', hm'⟩, fun h => ?_⟩
  obtain ⟨x, -, hx⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    ((continuous_apply (0 : Fin n)).comp (continuous_snd.comp hj.continuous)).continuousOn
  obtain ⟨y, hy⟩ := h.superset ⟨x, rfl⟩
  have hxy : (j y).2 0 = (j x).2 0 + 1 :=
    congrArg (fun t : (Fin r → ℝ) × (Fin n → ℝ) => t.2 0) (extendZeroProd_injective r n hy)
  exact absurd (hxy.symm.trans_le (hx (mem_univ y))) (by simp)

omit [T2Space M] [SecondCountableTopology M] [BoundarylessManifold (𝓡∂ n) M] in
/-- Two markings of one vertex differ by exactly one diffeomorphism, and it carries the framing
to itself. -/
theorem existsUnique_diffeomorph_of_isMarking {K : Fin n → SimplexCategory}
    {p : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌} {r r' : ℕ}
    {j : M → (Fin r → ℝ) × (Fin n → ℝ)} {j' : M → (Fin r' → ℝ) × (Fin n → ℝ)}
    (h : PBordFrGamma.IsMarking p M F j) (h' : PBordFrGamma.IsMarking p M F j') :
    ∃ e : M ≃ₘ^∞⟮𝓡∂ n, 𝓡∂ n⟯ M,
      (∀ x, extendZeroProd r' n (j' (e x)) = extendZeroProd r n (j x)) ∧
      (∀ x v, mfderiv (𝓡∂ n) (𝓡∂ n) e x (F x v) = F (e x) v) ∧
      ∀ e' : M → M, (∀ x, extendZeroProd r' n (j' (e' x)) = extendZeroProd r n (j x)) →
        e' = e := by
  obtain ⟨hj, hinj, hd, hs, hf⟩ := h
  obtain ⟨hj', hinj', hd', hs', hf'⟩ := h'
  obtain ⟨e, he⟩ := exists_diffeomorph_of_range_toInf_eq (ExtSimplex.vertex 0) hj hinj hd
    hj' hinj' hd' (hs.symm.trans hs')
  have hpt : ∀ x, extendZeroProd r' n (j' (e x)) = extendZeroProd r n (j x) := fun x =>
    Prod.ext (congrArg (fun t : TotalInf n 0 => t.1) (he x))
      (congrArg (fun t : TotalInf n 0 => t.2.1) (he x))
  refine ⟨e, hpt, fun x v => ?_, fun e' he' => funext fun x =>
    hinj' (extendZeroProd_injective r' n ((he' x).trans (hpt x).symm))⟩
  -- the embedding through `e` and the enlarged first one agree
  have hcomp : j' ∘ e = padProd r r' n ∘ j := funext fun x => eq_padProd_of_toInf_eq (he x)
  have hker : ∀ u, extendZeroProd r n u ∈ range (extendZeroProd r' n) →
      extendZeroProd r' n (padProd r r' n u) = extendZeroProd r n u := by
    rintro u ⟨w, hw⟩
    have : padProd r r' n u = w := (eq_padProd_of_toInf_eq (u := u) (u' := w)
      (s := ExtSimplex.vertex 0) (Prod.ext (congrArg (fun t : (ℕ → ℝ) × (Fin n → ℝ) => t.1) hw :)
        (Prod.ext (congrArg (fun t : (ℕ → ℝ) × (Fin n → ℝ) => t.2) hw :) rfl))).symm
    rw [this, hw]
  have hchain : mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r' → ℝ) × (Fin n → ℝ)) (j' ∘ e) x =
      (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r' → ℝ) × (Fin n → ℝ)) j' (e x)).comp
        (mfderiv (𝓡∂ n) (𝓡∂ n) e x) :=
    mfderiv_comp x (hj'.mdifferentiableAt (by simp))
      (e.contMDiff_toFun.mdifferentiableAt (by simp))
  have hchain' : mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r' → ℝ) × (Fin n → ℝ)) (padProd r r' n ∘ j) x =
      (padProd r r' n).comp (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j x) := by
    rw [mfderiv_comp x ((padProd r r' n).differentiableAt.mdifferentiableAt)
      (hj.mdifferentiableAt (by simp)), mfderiv_eq_fderiv, ContinuousLinearMap.fderiv]
    rfl
  -- both framings give the same vector at the common point
  let D := mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j x
  let D' := mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r' → ℝ) × (Fin n → ℝ)) j' (e x)
  have hmem : ∀ v, extendZeroProd r' n (D' (F (e x) v)) = extendZeroProd r n (D (F x v)) :=
    fun v => StableStrTuple.eq_of_mem_graph p 0
      (x := Total.toInf ((j x).1, (j x).2, ExtSimplex.vertex 0))
      (w := fun v => extendZeroProd r n (D (F x v))) (hf x) (he x ▸ hf' (e x) v)
  apply hd' (e x)
  apply extendZeroProd_injective r' n
  have h1 : D' (mfderiv (𝓡∂ n) (𝓡∂ n) e x (F x v)) = padProd r r' n (D (F x v)) := by
    have := congrArg (fun L => L (F x v)) (hchain.symm.trans (hcomp ▸ hchain'))
    exact this
  refine (congrArg _ h1).trans ((hker _ ⟨D' (F (e x) v), hmem v⟩).trans (hmem v).symm)

end FurtherTheory.FramedMarking
