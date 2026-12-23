import Canon.Lemmas.StatementNotions.PLSkeinModule.Boundary

/-!
# Boundaries of blob diagrams with one embedded blob

## Main results

* `PLBlob.LocalRelations.ker_toSkeinModule`: a chain of degree zero in the blob complex vanishes in
  the skein module exactly if it is a combination of the boundaries of diagrams with one embedded
  blob.
-/

open Set PLTopology PLBlob CategoryTheory

universe w

namespace PLBlob.LocalRelations

open SystemOfFields SignedTuples

variable {n : ℕ} {S : SystemOfFields (n + 1)} {X : Manifold (n + 1)} {K : Type w} [CommRing K]
  (U : LocalRelations S K) {c : S.Field X.boundary}

/-- The boundary of a diagram with one embedded blob vanishes in the skein module.  The complement
of the blob is given by a gluing. -/
theorem toSkeinModule_d_chain {A : Fin 1 ↪ Blob X} {x : {x : S.Field X // S.bd x = c}}
    {v : ∀ b : Blob X, S.Field b.ball →₀ K} (hx : U.IsDiagram {c} (entries A) x.1 v)
    {R M : Manifold (n + 1)} {i : (A 0).ball → M} {j : R → M} {g : Gluing M X}
    (hij : Manifold.IsSum i j) (hi : g.proj ∘ i = (A 0).map) (hA : Function.Injective (A 0).map)
    (hj : Function.Injective (g.proj ∘ j)) {r : S.Field R} (hr : S.Restricts (g.proj ∘ j) x.1 r) :
    U.toSkeinModule c ((U.blobComplex {c}).d 1 0 (U.chain {c} A x.1 v)) = 0 := by
  have hmin : Minimal (· ∈ entries A) (A 0) := ⟨by simp, fun b hb _ => by
    obtain ⟨k, -, rfl⟩ := Finset.mem_map.1 hb
    rw [Subsingleton.elim k 0]⟩
  have hrange : range (g.proj ∘ j) = closure (range (A 0).map)ᶜ :=
    hi ▸ (GluingSequence.glue g (.homeo (.refl _))).range_comp_right hij
  have hu := hx.2 _ hmin
  refine (congrArg (U.toSkeinModule c) (d_chain hx)).trans ((toSkeinModule_fieldChains _).trans
    ((Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨(A 0).ball, R, M, i, j, g,
      (A 0).isBall_ball, _, v (A 0), r, replaceOn (A 0) x, hij, hi.symm ▸ hA, hj, hu,
      fun y hy => ⟨?_, (hx.1.1.sameOutside_replace hmin y).restricts hj.injOn hrange hr⟩, rfl⟩)))
  have := (hx.1.1.replace hmin y).restricts hmin.1
  rw [hi]
  rwa [hx.1.1.restrict_replace_self hmin (U.bd_eq_of_mem hu y hy).symm] at this

/-- A submodule that contains the boundaries of all diagrams with one embedded blob contains the
local relations. -/
theorem fieldChains_mem {T : Submodule K ((U.blobComplex {c}).X 0)}
    (hT : ∀ (A : Fin 1 ↪ Blob X) (x : {x : S.Field X // S.bd x = c})
      (v : ∀ b : Blob X, S.Field b.ball →₀ K) (R M : Manifold (n + 1)) (i : (A 0).ball → M)
      (j : R → M) (g : Gluing M X) (r : S.Field R), U.IsDiagram {c} (entries A) x.1 v →
        Manifold.IsSum i j → g.proj ∘ i = (A 0).map → Function.Injective (A 0).map →
        Function.Injective (g.proj ∘ j) → S.Restricts (g.proj ∘ j) x.1 r →
        (U.blobComplex {c}).d 1 0 (U.chain {c} A x.1 v) ∈ T)
    {w : {x : S.Field X // S.bd x = c} →₀ K} (hw : w ∈ U.relations c) :
    U.fieldChains c w ∈ T := by
  classical
  refine (Submodule.span_le.2 ?_ : U.relations c ≤ T.comap (U.fieldChains c)) hw
  rintro _ ⟨B, R, M, i, j, g, hB, b, u, r, glued, hij, hgi, hgj, hu, hg, rfl⟩
  obtain rfl | hu0 := eq_or_ne u 0
  · rw [Finsupp.mapDomain_zero]
    exact zero_mem _
  obtain ⟨y₀, hy₀⟩ := Finsupp.support_nonempty_iff.2 hu0
  let s : GluingSequence M X := .glue g (.homeo (.refl _))
  obtain ⟨q, e, he⟩ := Blob.exists_of_isPart hB ⟨M, s, .first hij rfl⟩
  have hs (y) (hy : y ∈ u.support) : ∃ m, S.Splits s (glued y).1 m ∧ S.Restricts i m y ∧
      S.Restricts j m r := by
    obtain ⟨m, hmi, hmj⟩ := S.exists_sum hij y r
    exact ⟨m, ⟨_, S.restricts_id _, S.restricts_sum hij hmi hmj (hg y hy).1 (hg y hy).2⟩, hmi, hmj⟩
  have hr (y) (hy : y ∈ u.support) : S.Restricts q.map (glued y).1 (S.map e.symm y) :=
    he ▸ S.restricts_comp (hg y hy).1 (S.restricts_map_symm e.symm y)
  obtain ⟨m₀, hm₀, hi₀, hj₀⟩ := hs y₀ hy₀
  have hcut : S.IsCut {q} (glued y₀).1 := ⟨M, s, m₀, hm₀, fun b hb =>
    Finset.mem_singleton.1 hb ▸ he ▸ hasPart_comp_homeo (.first hij rfl) e⟩
  have hv : u.mapDomain (S.map e.symm) ∈ U.relOn q (glued y₀).1 := by
    rw [relOn, restrict_eq (hr y₀ hy₀), S.bd_map, U.bd_eq_of_mem hu y₀ hy₀, ← U.map_rel hB]
    exact Submodule.mem_map_of_mem hu
  let A : Fin 1 ↪ Blob X := ⟨fun _ => q, Function.injective_of_subsingleton _⟩
  have hA : entries A = {q} := Finset.map_singleton A 0
  have hdiag : U.IsDiagram {c} (entries A) (glued y₀).1
      (Function.update 0 q (u.mapDomain (S.map e.symm))) := by
    refine ⟨⟨hA ▸ hcut, (glued y₀).2⟩, fun t ht => ?_⟩
    obtain rfl := Finset.mem_singleton.1 (hA ▸ ht.1)
    rwa [Function.update_self]
  have key := hT A (glued y₀) _ R M (i ∘ e) j g r hdiag ⟨hij.isPL_left.comp e.isPL, hij.isPL_right,
    hij.injective_left.comp (EquivLike.injective e), hij.injective_right,
    (EquivLike.surjective e).range_comp i ▸ hij.isCompl_range⟩ he
    (he ▸ hgi.comp (EquivLike.injective e)) hgj (hg y₀ hy₀).2
  rw [d_chain hdiag, show A 0 = q from rfl, Function.update_self, ← Finsupp.mapDomain_comp] at key
  refine (Finsupp.mapDomain_congr fun y hy => Subtype.ext (replace_eq ?_ (hr y hy))).subst
    (motive := fun w => U.fieldChains c w ∈ T) key
  obtain ⟨m, hm, hi, hj⟩ := hs y hy
  exact he ▸ SameOutside.comp_homeo ⟨R, M, i, j, s, m₀, m, hij, rfl, hm₀, hm,
    S.bd_eq_of_summands hij hi₀ hi hj₀ hj ((U.bd_eq_of_mem hu y₀ hy₀).trans
      (U.bd_eq_of_mem hu y hy).symm) rfl, r, hj₀, hj⟩ e

variable (c) in
/-- The kernel of the quotient map to the skein module is spanned by the boundaries of the blob
diagrams that have one blob, which is embedded in the manifold and has a manifold as complement. -/
theorem ker_toSkeinModule : LinearMap.ker (U.toSkeinModule c).hom =
    .span K {z | ∃ (A : Fin 1 ↪ Blob X) (x : {x : S.Field X // S.bd x = c})
      (v : ∀ b : Blob X, S.Field b.ball →₀ K) (R M : Manifold (n + 1)) (i : (A 0).ball → M)
      (j : R → M) (g : Gluing M X) (r : S.Field R), U.IsDiagram {c} (entries A) x.1 v ∧
        Manifold.IsSum i j ∧ g.proj ∘ i = (A 0).map ∧ Function.Injective (A 0).map ∧
        Function.Injective (g.proj ∘ j) ∧ S.Restricts (g.proj ∘ j) x.1 r ∧
        (U.blobComplex {c}).d 1 0 (U.chain {c} A x.1 v) = z} := by
  refine le_antisymm (fun z hz => ?_) (Submodule.span_le.2 ?_)
  · obtain ⟨w, rfl⟩ := (U.fieldChains_bijective c).2 z
    refine U.fieldChains_mem (fun A x v R M i j g r h1 h2 h3 h4 h5 h6 => ?_)
      ((Submodule.Quotient.mk_eq_zero _).1 ((toSkeinModule_fieldChains w).symm.trans hz))
    exact Submodule.subset_span ⟨A, x, v, R, M, i, j, g, r, h1, h2, h3, h4, h5, h6, rfl⟩
  · rintro _ ⟨A, x, v, R, M, i, j, g, r, h1, h2, h3, h4, h5, h6, rfl⟩
    exact U.toSkeinModule_d_chain h1 h2 h3 h4 h5 h6

end PLBlob.LocalRelations
