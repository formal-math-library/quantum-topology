import Canon.HigherFusion.GappedBoundary.BoundaryTheory
import Canon.Lemmas.FurtherTheory.EmbeddedBordismBox
import Canon.Lemmas.FurtherNotions.SingularManifold.SubmanifoldCharts

/-!
# Closed cells are closed manifolds

A closed cell of dimension `k` of the `n`-framed bordisms is thickened by an interval in each of the
last `n - k` directions.  Over every point of these intervals its manifold is a nonempty closed
manifold of dimension `k`, and a vertex of the same level for which this holds over one point is a
closed cell.

## Main results

* `HigherFusion.isClosedCell_iff_exists_closedManifold`: the equivalence.
-/

open CategoryTheory Simplicial Opposite Bundle Set Function HigherCat HigherBord
open scoped Manifold ContDiff

namespace HigherFusion

section

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- The part of a submanifold in a fibre of a linear map has a local equation at each point at which
the map is submersive. -/
theorem exists_isLocalEquation_inter_fibre {M : Set E} {x : E} {c : ℕ} {F : E → Fin c → ℝ}
    (h : IsLocalEquation M x F) (p : E →L[ℝ] W) (hp : ∀ w, ∃ e, fderiv ℝ F x e = 0 ∧ p e = w) :
    ∃ G : E → Fin (c + Module.finrank ℝ W) → ℝ, IsLocalEquation (M ∩ {e | p e = p x}) x G := by
  obtain ⟨hF, hs, U, hU, hxU, hMU⟩ := h
  let L : ((Fin c → ℝ) × W) ≃L[ℝ] (Fin (c + Module.finrank ℝ W) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  have hd : HasFDerivAt (fun e => L (F e, p e - p x))
      ((L : ((Fin c → ℝ) × W) →L[ℝ] _).comp ((fderiv ℝ F x).prod p)) x :=
    L.hasFDerivAt.comp x
      ((hF.differentiable (by simp) _).hasFDerivAt.prodMk (p.hasFDerivAt.sub_const _))
  refine ⟨fun e => L (F e, p e - p x),
    L.contDiff.comp (hF.prodMk (p.contDiff.sub contDiff_const)), fun y => ?_, U, hU, hxU, ?_⟩
  · obtain ⟨e₀, he₀⟩ := hs (L.symm y).1
    obtain ⟨e₁, he₁, hp₁⟩ := hp ((L.symm y).2 - p e₀)
    refine ⟨e₀ + e₁, ?_⟩
    rw [hd.fderiv]
    show L (fderiv ℝ F x (e₀ + e₁), p (e₀ + e₁)) = y
    rw [map_add, map_add, he₀, he₁, hp₁, add_zero, add_sub_cancel]
    exact L.apply_symm_apply y
  · ext e
    have h1 := Set.ext_iff.1 hMU e
    simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_ofPred_eq,
      EmbeddingLike.map_eq_zero_iff, Prod.mk_eq_zero, sub_eq_zero] at h1 ⊢
    tauto

end

/-- The number of the last directions. -/
theorem card_lastDirections {n k : ℕ} (hkn : k ≤ n) :
    Fintype.card {i : Fin n // k ≤ (i : ℕ)} + k = n := by
  have h1 : Fintype.card {i : Fin n // (i : ℕ) < k} = k := by
    rw [Fintype.card_subtype, Fin.card_filter_val_lt, min_eq_right hkn]
  have h2 := Fintype.card_subtype_compl fun i : Fin n => (i : ℕ) < k
  simp only [not_lt, Fintype.card_fin, h1] at h2
  omega

variable {n k : ℕ} {K : Fin n → SimplexCategory}
  {q : (((PBordFrGamma n n).obj (1 : ℕ)).obj (op K)) _⦋0⦌}

/-- **The manifold of a closed cell.** Over every point `t` of the intervals of the directions in
which a closed cell of dimension `k` is thickened, its manifold is a nonempty closed manifold of
dimension `k`. -/
theorem IsClosedCell.exists_closedManifold (h : IsClosedCell k q) {t : Fin n → ℝ}
    (ht : ∀ i : Fin n, k ≤ i → (q.1.1 i).a 0 (ExtSimplex.vertex 0) < t i ∧
      t i < (q.1.1 i).b 0 (ExtSimplex.vertex 0)) :
    ∃ (M : Unoriented.BordismB.ClosedManifold k) (r : ℕ)
      (j : M.carrier → (Fin r → ℝ) × (Fin n → ℝ)), Nonempty M.carrier ∧
      ContMDiff (𝓡 k) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞ j ∧ Function.Injective j ∧
      (∀ x, Injective (mfderiv (𝓡 k) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j x)) ∧
      range (fun x => Total.toInf ((j x).1, (j x).2, ExtSimplex.vertex 0)) =
        GraphInf.support (EuclideanSpace ℝ (Fin n))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) (q.1.2 0) ∩
          {y | ∀ i : Fin n, k ≤ i → y.2.1 i = t i} := by
  obtain ⟨hkn, hlen, hne, hbtw⟩ := h
  obtain ⟨⟨r, hr⟩, -⟩ := q.2
  obtain ⟨σ, hI, hG⟩ := hr 0
  have hsupp : GraphInf.support (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) (q.1.2 0) = Total.toInf '' σ.M := by
    rw [← hG]
    exact σ.image_graphInf
  have hσ : ∀ x ∈ σ.M, ∀ i : Fin n, (i : ℕ) < k →
      (σ.I i).b 0 x.2.2 < x.2.1 i ∧ x.2.1 i < (σ.I i).a (Fin.last _) x.2.2 := by
    intro x hx i hi
    have h1 : Total.toInf x ∈ GraphInf.support (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) (q.1.2 0) := by
      rw [hsupp]
      exact ⟨x, hx, rfl⟩
    obtain ⟨z, hz, hzx⟩ := h1
    have h2 := hbtw z hz i hi
    rw [show z.1.1 = x.toInf from hzx] at h2
    rw [hI, ExtSimplex.eq_vertex_zero x.2.2]
    exact h2
  have hlast : ∀ i : Fin n, k ≤ i → ∀ j : Fin ((K i).len + 1), j = 0 := fun i hi j => by
    have h1 := hlen i
    rw [if_neg (not_lt.2 hi)] at h1
    exact Fin.ext (by have := j.2; simp only [Fin.val_zero]; omega)
  have hbox : ∀ x ∈ σ.M, ∀ i : Fin n, k ≤ i →
      (σ.I i).a 0 x.2.2 < x.2.1 i ∧ x.2.1 i < (σ.I i).b 0 x.2.2 := fun x hx i hi => by
    have h1 := σ.subset_box x hx i
    rwa [hlast i hi (Fin.last _)] at h1
  let N : Set ((Fin r → ℝ) × (Fin n → ℝ)) := {y | (y.1, y.2, ExtSimplex.vertex 0) ∈ σ.M}
  let p : (Fin r → ℝ) × (Fin n → ℝ) →L[ℝ] ({i : Fin n // k ≤ (i : ℕ)} → ℝ) :=
    (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.1).comp
      (ContinuousLinearMap.snd ℝ _ _)
  let T : {i : Fin n // k ≤ (i : ℕ)} → ℝ := fun i => t i.1
  -- the manifold is submersive over the last directions
  have hsub : ∀ y ∈ N, ∃ (c : ℕ) (F : (Fin r → ℝ) × (Fin n → ℝ) → Fin c → ℝ),
      c + n = Module.finrank ℝ ((Fin r → ℝ) × (Fin n → ℝ)) ∧ IsLocalEquation N y F ∧
        ∀ w, ∃ e, fderiv ℝ F y e = 0 ∧ p e = w := by
    intro y hy
    rcases hkn.lt_or_eq with hlt | rfl
    · obtain ⟨-, c, F, hc, hF, -, hT⟩ := σ.toPBordSimplex.isSubmersiveOnAt_base ⟨k, hlt⟩ 0 y hy
        (hbox _ hy ⟨k, hlt⟩ le_rfl).1.le (hbox _ hy ⟨k, hlt⟩ le_rfl).2.le
      refine ⟨c, F, hc, hF, fun w => ?_⟩
      obtain ⟨e, he, hpe⟩ := hT (fun m => w ⟨m.1, m.2⟩) Submodule.mem_top
      exact ⟨e, he, funext fun i => congrFun hpe ⟨i.1, i.2⟩⟩
    · obtain ⟨c, F, hc, hF⟩ := σ.toPBordSimplex.isSubmanifold_base y hy
      have : IsEmpty {i : Fin k // k ≤ (i : ℕ)} := ⟨fun i => absurd i.1.2 (not_lt.2 i.2)⟩
      exact ⟨c, F, hc, hF, fun w => ⟨0, map_zero _, Subsingleton.elim _ _⟩⟩
  have hcard : Module.finrank ℝ ({i : Fin n // k ≤ (i : ℕ)} → ℝ) + k = n := by
    rw [Module.finrank_fintype_fun_eq_card, card_lastDirections hkn]
  have hS : IsSubmanifold k (N ∩ {e | p e = T}) := by
    rintro y ⟨hy, hyT⟩
    obtain ⟨c, F, hc, hF, hp⟩ := hsub y hy
    obtain ⟨G, hG⟩ := exists_isLocalEquation_inter_fibre hF p hp
    rw [show p y = T from hyT] at hG
    exact ⟨_, G, by omega, hG⟩
  let v : ExtSimplex 0 := ExtSimplex.vertex 0
  have hcpt : IsCompact (N ∩ {e | p e = T}) := by
    let l : Fin n → ℝ := fun i => if (i : ℕ) < k then (σ.I i).b 0 v else t i
    let u : Fin n → ℝ := fun i => if (i : ℕ) < k then (σ.I i).a (Fin.last _) v else t i
    have hC : Icc l u ×ˢ (univ : Set (ExtSimplex 0)) ⊆ boxFamily σ.I := by
      rintro ⟨w, s⟩ ⟨⟨h1, h2⟩, -⟩ i
      have h3 := h1 i
      have h4 := h2 i
      obtain rfl : s = v := Subsingleton.elim _ _
      by_cases hi : (i : ℕ) < k
      · simp only [l, u, if_pos hi] at h3 h4
        exact ⟨((σ.I i).lt 0 v).trans_le h3, h4.trans_lt ((σ.I i).lt _ v)⟩
      · simp only [l, u, if_neg hi] at h3 h4
        have h5 := ht i (not_lt.1 hi)
        rw [← hI] at h5
        rw [hlast i (not_lt.1 hi) (Fin.last _)]
        exact ⟨h5.1.trans_le h3, h4.trans_lt h5.2⟩
    have hc := σ.proper _ hC (isCompact_Icc.prod isCompact_univ)
    convert hc.image (f := fun x => (x.1, x.2.1)) (by fun_prop) using 1
    ext y
    constructor
    · rintro ⟨hy, hyT⟩
      refine ⟨(y.1, y.2, v), ⟨hy, ⟨fun i => ?_, fun i => ?_⟩, mem_univ _⟩, rfl⟩
      · by_cases hi : (i : ℕ) < k
        · simpa only [l, if_pos hi] using (hσ _ hy i hi).1.le
        · exact (if_neg hi).le.trans (congrFun hyT ⟨i, not_lt.1 hi⟩).ge
      · by_cases hi : (i : ℕ) < k
        · simpa only [u, if_pos hi] using (hσ _ hy i hi).2.le
        · exact (congrFun hyT ⟨i, not_lt.1 hi⟩).le.trans (if_neg hi).ge
    · rintro ⟨x, ⟨hx, ⟨h1, h2⟩, -⟩, rfl⟩
      refine ⟨?_, funext fun i => le_antisymm ?_ ?_⟩
      · show (x.1, x.2.1, v) ∈ σ.M
        rwa [Subsingleton.elim v x.2.2]
      · exact (h2 i.1).trans (if_neg (not_lt.2 i.2)).le
      · exact (if_neg (not_lt.2 i.2)).ge.trans (h1 i.1)
  have hM : σ.M.Nonempty := by
    obtain ⟨z, hz⟩ := hne
    have h1 : z.1.1 ∈ Total.toInf '' σ.M := hsupp ▸ ⟨z, hz, rfl⟩
    exact h1.imp fun _ h => h.1
  have hnonempty : (N ∩ {e | p e = T}).Nonempty := by
    rcases hkn.lt_or_eq with hlt | rfl
    · have h1 := σ.toPBordSimplex.eq_empty_or_image_upperCoords_eq ⟨k, hlt⟩
        (fun x hx => ⟨0, (hbox x hx _ le_rfl).1.le, (hbox x hx _ le_rfl).2.le⟩)
        fun x hx i hi => ⟨(hσ x hx i hi).1.le, (hσ x hx i hi).2.le⟩
      have h2 := h1.resolve_left hM.ne_empty
      let w : Fin n → ℝ := fun i => if (i : ℕ) < k then ((σ.I i).a 0 v + (σ.I i).b 0 v) / 2 else t i
      have hw : (w, v) ∈ boxFamily σ.I := by
        intro i
        by_cases hi : (i : ℕ) < k
        · have h3 := (σ.I i).lt 0 v
          have h4 := (σ.I i).b_mono 0 (Fin.last _) (Fin.zero_le _) v
          simp only [w, if_pos hi]
          constructor <;> linarith
        · have h5 := ht i (not_lt.1 hi)
          rw [← hI] at h5
          rw [hlast i (not_lt.1 hi) (Fin.last _)]
          simpa only [w, if_neg hi] using h5
      obtain ⟨x, hx, hxw⟩ := h2.superset ⟨_, hw, rfl⟩
      refine ⟨(x.1, x.2.1), ?_, funext fun i => ?_⟩
      · show (x.1, x.2.1, v) ∈ σ.M
        rwa [Subsingleton.elim v x.2.2]
      · exact (congrFun (congrArg Prod.fst hxw) ⟨i.1, i.2⟩).trans (if_neg (not_lt.2 i.2))
    · obtain ⟨x, hx⟩ := hM
      have : IsEmpty {i : Fin k // k ≤ (i : ℕ)} := ⟨fun i => absurd i.1.2 (not_lt.2 i.2)⟩
      refine ⟨(x.1, x.2.1), ?_, Subsingleton.elim _ _⟩
      show (x.1, x.2.1, v) ∈ σ.M
      rwa [Subsingleton.elim v x.2.2]
  have : CompactSpace ↥(N ∩ {e | p e = T}) := isCompact_iff_compactSpace.1 hcpt
  obtain ⟨_, _, hs, hd, -⟩ := exists_chartedSpace_of_isSubmanifold (X := ↥(N ∩ {e | p e = T}))
    .subtypeVal (by rwa [Subtype.range_coe])
  refine ⟨⟨↥(N ∩ {e | p e = T})⟩, r, Subtype.val, hnonempty.to_subtype, hs,
    Subtype.val_injective, hd, ?_⟩
  rw [hsupp]
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨⟨_, x.2.1, rfl⟩, fun i hi => congrFun x.2.2 ⟨i, hi⟩⟩
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    refine ⟨⟨(x.1, x.2.1), ?_, funext fun i => hy i.1 i.2⟩, ?_⟩
    · show (x.1, x.2.1, v) ∈ σ.M
      rwa [Subsingleton.elim v x.2.2]
    · show Total.toInf (x.1, x.2.1, v) = x.toInf
      rw [Subsingleton.elim v x.2.2]

/-- If over one point `t` of the last directions the part of a vertex is a nonempty closed manifold,
then the vertex has no points over the intervals of the first directions. -/
theorem isClosedCell_of_closedManifold (hkn : k ≤ n)
    (hK : ∀ i, (K i).len = if (i : ℕ) < k then 1 else 0) {t : Fin n → ℝ}
    (ht : ∀ i : Fin n, k ≤ i → (q.1.1 i).a 0 (ExtSimplex.vertex 0) < t i ∧
      t i < (q.1.1 i).b 0 (ExtSimplex.vertex 0))
    {M : Type*} [TopologicalSpace M] [CompactSpace M] [Nonempty M] {j : M → TotalInf n 0}
    (hj : ∀ i, Continuous fun a => (j a).2.1 i)
    (hjr : range j = GraphInf.support (EuclideanSpace ℝ (Fin n))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) (q.1.2 0) ∩
          {y | ∀ i : Fin n, k ≤ i → y.2.1 i = t i}) : IsClosedCell k q := by
  obtain ⟨⟨r, hr⟩, -⟩ := id q.2
  obtain ⟨σ, hI, hG⟩ := hr 0
  have hsupp : GraphInf.support (EuclideanSpace ℝ (Fin n))
      (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) (q.1.2 0) = Total.toInf '' σ.M := by
    rw [← hG]
    exact σ.image_graphInf
  have hne : (q.1.2 0).Nonempty := by
    obtain ⟨x⟩ := ‹Nonempty M›
    obtain ⟨z, hz, -⟩ := (hjr.le (mem_range_self x)).1
    exact ⟨z, hz⟩
  have key : ∀ i : Fin n, (i : ℕ) < k → ∀ z ∈ σ.M,
      (σ.I i).b 0 (ExtSimplex.vertex 0) < z.2.1 i ∧
        z.2.1 i < (σ.I i).a (Fin.last _) (ExtSimplex.vertex 0) := by
    intro i
    obtain ⟨l, rfl⟩ : ∃ l, n = 1 + l := ⟨n - 1, by have := i.2; omega⟩
    induction i using WellFoundedLT.induction with
    | ind i ih =>
    intro hik x hx
    have hc : IsCompact (range fun a => (j a).2.1 i) := isCompact_range (hj i)
    have hbox : ∀ a, (σ.I i).a 0 (ExtSimplex.vertex 0) < (j a).2.1 i ∧
        (j a).2.1 i < (σ.I i).b (Fin.last _) (ExtSimplex.vertex 0) := fun a => by
      have h1 := (hjr.le (mem_range_self a)).1
      rw [hsupp] at h1
      obtain ⟨y, hy, hya⟩ := h1
      have h2 := σ.subset_box y hy i
      rw [Subsingleton.elim y.2.2 (ExtSimplex.vertex 0)] at h2
      rw [← hya]
      exact h2
    have hall : ∀ m : Fin ((K i).len + 1), (σ.I i).a m (ExtSimplex.vertex 0) ≤ x.2.1 i →
        x.2.1 i ≤ (σ.I i).b m (ExtSimplex.vertex 0) →
        Icc ((σ.I i).a m (ExtSimplex.vertex 0)) ((σ.I i).b m (ExtSimplex.vertex 0)) ⊆
          range fun a => (j a).2.1 i := by
      intro m h1 h2
      rw [← closure_Ioo ((σ.I i).lt m _).ne]
      refine closure_minimal (fun c hcm => ?_) hc.isClosed
      let t' : Fin (1 + l) → ℝ := fun a => if a = i then c else if (a : ℕ) < k then
        ((σ.I a).a 0 (ExtSimplex.vertex 0) + (σ.I a).b 0 (ExtSimplex.vertex 0)) / 2 else t a
      have ht'i : t' i = c := if_pos rfl
      obtain ⟨y, hy, hyt⟩ := FurtherTheory.exists_mem_of_mem_interval (σ := σ.toPBordSimplex)
        (t := t') (fun i' hi' z hz => ih i' hi' ((show (i' : ℕ) < i from hi').trans hik) z hz) hx
        ⟨h1, h2⟩ (ht'i.symm ▸ hcm) fun a ha => by
          have h3 := (σ.I a).lt 0 (ExtSimplex.vertex 0)
          have h4 := (σ.I a).b_mono 0 (Fin.last _) (Fin.zero_le _) (ExtSimplex.vertex 0)
          by_cases hak : (a : ℕ) < k
          · simp only [t', if_neg ha, if_pos hak]
            constructor <;> linarith
          · simp only [t', if_neg ha, if_neg hak]
            have h5 := ht a (not_lt.1 hak)
            rw [← hI] at h5
            exact ⟨h5.1, h5.2.trans_le h4⟩
      have hyj : Total.toInf y ∈ range j := by
        rw [hjr, hsupp]
        refine ⟨⟨y, hy, rfl⟩, fun a ha => ?_⟩
        have h3 : i < a := hik.trans_le ha
        refine (hyt a h3.le).trans ?_
        simp only [t', if_neg h3.ne', if_neg (not_lt.2 ha)]
      obtain ⟨a, ha⟩ := hyj
      exact ⟨a, (congrArg (fun z => z.2.1 i) ha).trans ((hyt i le_rfl).trans ht'i)⟩
    have hx' := σ.subset_box x hx i
    rw [Subsingleton.elim x.2.2 (ExtSimplex.vertex 0)] at hx'
    constructor
    · by_contra h
      obtain ⟨a, ha⟩ := hall 0 hx'.1.le (not_lt.1 h) (left_mem_Icc.2 ((σ.I i).lt 0 _).le)
      exact (hbox a).1.ne' ha
    · by_contra h
      obtain ⟨a, ha⟩ := hall (Fin.last _) (not_lt.1 h) hx'.2.le
        (right_mem_Icc.2 ((σ.I i).lt _ _).le)
      exact (hbox a).2.ne ha
  refine ⟨hkn, hK, hne, fun z hz i hi => ?_⟩
  have h1 : z.1.1 ∈ Total.toInf '' σ.M := hsupp ▸ ⟨z, hz, rfl⟩
  obtain ⟨x, hx, hxz⟩ := h1
  have h2 := key i hi x hx
  rw [hI] at h2
  rw [← hxz]
  exact h2

/-- **Closed cells are closed manifolds.** A vertex of the level with one step in the first `k` of
`n` directions is a closed cell of dimension `k` exactly when its part over a point `t` of the last
directions is a nonempty closed manifold of dimension `k`. -/
theorem isClosedCell_iff_exists_closedManifold (hkn : k ≤ n)
    (hK : ∀ i, (K i).len = if (i : ℕ) < k then 1 else 0) {t : Fin n → ℝ}
    (ht : ∀ i : Fin n, k ≤ i → (q.1.1 i).a 0 (ExtSimplex.vertex 0) < t i ∧
      t i < (q.1.1 i).b 0 (ExtSimplex.vertex 0)) :
    IsClosedCell k q ↔ ∃ (M : Unoriented.BordismB.ClosedManifold k) (r : ℕ)
      (j : M.carrier → (Fin r → ℝ) × (Fin n → ℝ)), Nonempty M.carrier ∧
      ContMDiff (𝓡 k) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞ j ∧ Function.Injective j ∧
      (∀ x, Injective (mfderiv (𝓡 k) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j x)) ∧
      range (fun x => Total.toInf ((j x).1, (j x).2, ExtSimplex.vertex 0)) =
        GraphInf.support (EuclideanSpace ℝ (Fin n))
            (Bundle.Trivial PUnit (EuclideanSpace ℝ (Fin n))) (q.1.2 0) ∩
          {y | ∀ i : Fin n, k ≤ i → y.2.1 i = t i} := by
  refine ⟨fun h => h.exists_closedManifold ht, fun ⟨M, r, j, hM, hj, _, _, hjr⟩ =>
    isClosedCell_of_closedManifold hkn hK ht
      (fun i => (continuous_apply i).comp (continuous_snd.comp hj.continuous)) hjr⟩

end HigherFusion
