import Canon.Lemmas.Links2.Proofs.Subfactor.StringAlgebra
import Canon.Lemmas.Subfactor.StringAlgebra.Vertex

/-!
# Traces and initial vertices of string algebras

The string algebra of a finite graph without multiple edges whose strings start at the vertices of
one side is isomorphic to that of its official graph. The isomorphism respects the traces and the
projections onto the strings that start at one vertex.

## Main results

* `Published2.Links.StringAlgebra.levelTrace_levelEquiv`: the traces on the strings of one length.
* `Published2.Links.StringAlgebra.tr_algEquiv`: the traces of the string algebras.
* `Published2.Links.StringAlgebra.levelEquiv_startProj`: the projections onto the strings that start
  at one vertex.
-/

namespace Published2.Links.StringAlgebra

variable {K : Subfactor.StringGraph} [Nonempty K.V] {n : ℕ}

variable (K) in
/-- The total weight of the edges from `⋆` is that of the initial vertices. -/
theorem finsum_weight_start :
    ∑ᶠ s : Σ v, (official K).Start v, (official K).weight s.1 = K.mass := by
  let e : (Σ v, (official K).Start v) ≃ {v // K.start v} :=
    { toFun := fun s => ⟨s.1, s.2.down⟩
      invFun := fun v => ⟨v.1, ⟨v.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← finsum_comp_equiv e.symm, finsum_eq_sum_of_fintype, Subfactor.StringGraph.mass,
    ← Finset.sum_filter, Finset.sum_subtype (p := K.start) _ fun v => by simp]
  rfl

/-- **The traces on the strings of one length agree.** This holds for every graph with a vertex, on
every matrix on the paths of that length. -/
theorem levelTrace_levelEquiv (x : K.Level n) :
    (official K).levelTrace n (levelEquiv K n x) = K.levelTr n x := by
  rw [K.levelTr_apply, ← finsum_weight_start K, ← div_eq_inv_mul]
  refine congrArg (fun z : ℂ => z / _) ?_
  rw [← finsum_comp_equiv (pathEquiv K n), finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [levelEquiv_apply]
  exact congrArg (fun q => (K.μ p.last : ℂ) * x.1 q q) (ofPath_toPath p)

/-- **The traces of the string algebras agree.** The isomorphism of the string algebras that agrees
with those of the algebras of each length respects the traces. -/
theorem tr_algEquiv {e : K.Alg ≃⋆ₐ[ℂ] (official K).Alg}
    (he : ∀ n x, e (K.ofLevel n x) = (official K).ofLevel n (levelEquiv K n x)) (x : K.Alg) :
    (official K).tr (e x) = K.tr x := by
  obtain ⟨n, a, rfl⟩ := K.exists_ofLevel x
  rw [he]
  exact levelTrace_levelEquiv a

/-- A path from `⋆` enters the graph at the first vertex that it runs through. -/
theorem ofPath_zero : ∀ {n : ℕ} {v : K.V} (p : (official K).Path n v), (ofPath p).1.1 0 = p.entry
  | _, _, .start _ => rfl
  | _, _, .snoc e p =>
    (congrArg (fun q => q.1 0) (Subfactor.StringGraph.Path.init_snoc _ _ (adj_ofPath e p))).trans
      (ofPath_zero p)

/-- **The projections onto the strings from one vertex agree.** For every length and every vertex,
the projection onto the paths that start at the vertex is the projection onto the paths from `⋆`
that enter the graph there. -/
theorem levelEquiv_startProj (v : K.V) :
    levelEquiv K n (K.startProj n v) = (official K).startProj n v := by
  ext w p q
  rw [levelEquiv_apply, Subfactor.StringGraph.startProj_apply, ofPath_zero,
    Paragroup.StringGraph.startProj, Matrix.diagonal_apply]
  have h : (ofPath p).1 = (ofPath q).1 ↔ p = q :=
    ((pathEquiv K n).symm.injective.eq_iff (a := ⟨w, p⟩) (b := ⟨w, q⟩)).trans
      ⟨fun h => sigma_mk_injective h, fun h => h ▸ rfl⟩
  simp only [h, ite_and]
  congr

end Published2.Links.StringAlgebra
