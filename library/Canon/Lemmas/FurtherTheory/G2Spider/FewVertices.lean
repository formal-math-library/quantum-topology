/-
G2 webs with few vertices by non-elliptic ones.
-/
import Canon.Lemmas.Skein.Spider.G2.Spanning
import Canon.Lemmas.WebCategory.StateSum

/-!
# G2 webs with few vertices

Loops and faces with at most five sides are removed without new vertices, so a web of single strands
is a combination of non-elliptic webs that have no more vertices than it.

* `FurtherTheory.G2Spider.exists_fewer`: an elliptic picture is a scalar or has fewer vertices.
* `FurtherTheory.G2Spider.mem_span_nonElliptic`: the combination.
-/

universe u

namespace FurtherTheory.G2Spider

open CategoryTheory PresentedBicategory Skein Skein.G2 Skein.PlanarWebSignature
  Skein.PlanarWebCategory

variable {K : Type u} [CommRing K] (v : Kˣ)

/-- The combinations of webs with fewer than `n` vertices. -/
def fewer (K : Type u) [CommRing K] (s t : List singleSignature.Colour) (n : ℕ) :
    Submodule K (singleSignature.Diagram K) :=
  Submodule.span K
    ((fun x : singleSignature.Web s t => layerProd K x.1) '' {x | numVertices x.1 < n})

/-- They are combinations of webs. -/
theorem fewer_le {s t : List singleSignature.Colour} {n : ℕ} : fewer K s t n ≤ webSpan K s t := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨x, -, rfl⟩
  exact prod_mem_cells x.2

/-- An elliptic picture is a loop, or modulo the relations it has fewer vertices. -/
theorem exists_fewer {s t : List singleSignature.Colour} {w : singleSignature.Web s t}
    (hw : Elliptic w) :
    (s = [] ∧ t = [] ∧ w.1 = loopLayers) ∨
      ∃ b ∈ fewer K s t (numVertices w.1), layerProd K w.1 - b ∈ singleRelations v s t := by
  cases hw with
  | loop => exact .inl ⟨rfl, rfl, rfl⟩
  | monogon => exact .inr ⟨0, zero_mem _, by rw [sub_zero]; exact Relation.monogon⟩
  | bigon =>
    refine .inr ⟨_, Submodule.smul_mem _ (-(power v 6 + power v 4 + power v 2 + power v (-2) +
      power v (-4) + power v (-6))) (Submodule.subset_span ⟨⟨[], rfl⟩, ?_, rfl⟩), ?_⟩
    · simp [numVertices, Piece.numVertices, bigonLayers]
    · rw [neg_smul, sub_neg_eq_add]
      exact Relation.bigon
  | polygon m =>
    have few : ∀ {k n : ℕ} {x : List singleSignature.Layer},
        singleSignature.IsWeb [] (strands k) x → numVertices x < n →
          layerProd K x ∈ fewVertices K k n := layerProd_mem_fewVertices
    refine .inr ?_
    fin_cases m
    · exact ⟨_, Submodule.smul_mem _ _ (few (by repeat' constructor) (by decide)),
        Relation.triangle⟩
    · refine ⟨layerProd K (polygonLayers 2) - _, ?_, by rw [sub_sub_cancel]; exact Relation.square⟩
      have htree : layerProd K treeLayers ∈ fewVertices K 4 4 :=
        few (by repeat' constructor) (by decide)
      rw [← sub_add, sub_add_cancel_left]
      exact add_mem (neg_mem (Submodule.smul_mem _ _
        (add_mem htree (rotated_mem_fewVertices htree)))) (Submodule.smul_mem _ _ (add_mem
          (few (by repeat' constructor) (by decide)) (few (by repeat' constructor) (by decide))))
    · exact ⟨_, Submodule.sum_mem _ fun i _ => rotated_iterate_mem_fewVertices
        (sub_mem (few (by repeat' constructor) (by decide))
          (few (by repeat' constructor) (by decide))) i, Relation.pentagon⟩

/-- A web that is not non-elliptic has an elliptic picture. -/
theorem exists_elliptic {s t : List singleSignature.Colour} {x : singleSignature.Web s t}
    (hx : ¬ IsNonElliptic (Quot.mk _ x)) :
    ∃ (s' t' : List singleSignature.Colour) (w : singleSignature.Web s' t'), Elliptic w ∧
      Contains x w := by
  by_contra h
  push Not at h
  refine hx fun y hy => ?_
  have hi : Isotopic x y := .symm _ _ (Quot.eqvGen_exact hy)
  have hy : ∀ {s' t' : List singleSignature.Colour} {w : singleSignature.Web s' t'}, Elliptic w →
      ¬ Contains y w := by
    rintro s' t' w hw ⟨l, r, below, above, z, h₁, h₂, e, hz⟩
    exact h s' t' w hw ⟨l, r, below, above, z, h₁, h₂, e, .trans _ _ _ hi hz⟩
  exact ⟨hy .loop, hy .monogon, hy .bigon, fun m => hy (.polygon m)⟩

/-- A web of single strands is a combination of non-elliptic webs with no more vertices. -/
theorem mem_span_nonElliptic {s t : List singleSignature.Colour} (d : singleSignature.Web s t) :
    layerProd K d.1 ∈ Submodule.span K ((fun x : singleSignature.Web s t => layerProd K x.1) ''
      {x | IsNonElliptic (Quot.mk _ x) ∧ numVertices x.1 ≤ numVertices d.1}) ⊔
        relSpan (singleRelations v) s t := by
  set good : ℕ → Submodule K (singleSignature.Diagram K) := fun n =>
    Submodule.span K ((fun x : singleSignature.Web s t => layerProd K x.1) ''
      {x | IsNonElliptic (Quot.mk _ x) ∧ numVertices x.1 ≤ n}) ⊔ relSpan (singleRelations v) s t
  have mono : ∀ {m n : ℕ}, m ≤ n → good m ≤ good n := fun h =>
    sup_le_sup_right (Submodule.span_mono (Set.image_mono fun x hx =>
      And.intro hx.1 (hx.2.trans h))) _
  suffices key : ∀ (n m : ℕ) (x : singleSignature.Web s t), numVertices x.1 = n →
      (loopWeight s t x.1).natAbs = m → layerProd K x.1 ∈ good n from key _ _ d rfl rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro x hn hm
  by_cases hx : IsNonElliptic (Quot.mk _ x)
  · exact Submodule.mem_sup_left (Submodule.subset_span ⟨x, ⟨hx, hn.le⟩, rfl⟩)
  obtain ⟨s', t', w, hw, l, r, below, above, y, hb, ha, e, hi⟩ := exists_elliptic hx
  have hQ : layerProd K x.1 - layerProd K y.1 ∈ good n :=
    Submodule.mem_sup_right (Hom₂.mk_eq_mk_iff.1 (homMk_eq_of_isotopic
      (rel := singleRelations v) (s := ⟨s⟩) (t := ⟨t⟩) hi))
  have hweb : ∀ {z}, singleSignature.IsWeb s' t' z →
      singleSignature.IsWeb s t (below ++ whiskLayers l r z ++ above) :=
    fun hz => (hb.append (hz.whisk l r)).append ha
  have hcount : n = numVertices below + numVertices w.1 + numVertices above := by
    rw [← hn, hi.numVertices_eq, e, numVertices_append, numVertices_append,
      numVertices_whiskLayers]
  suffices hy : layerProd K y.1 ∈ good n by simpa using add_mem hQ hy
  let ctx : singleSignature.Diagram K →ₗ[K] singleSignature.Diagram K :=
    (LinearMap.mulLeft K (layerProd K below)).comp
      ((LinearMap.mulRight K (layerProd K above)).comp (whisk K l r).toLinearMap)
  have hctx : ∀ z, ctx (layerProd K z) = layerProd K (below ++ whiskLayers l r z ++ above) :=
    fun z => by simp [ctx, layerProd, whiskLayers, whisk_prod]
  have hrel : ∀ {a}, a ∈ relSpan (singleRelations v) s' t' → ctx a ∈ good n := fun h =>
    Submodule.mem_sup_right (mul_mem_ideal_of_mem_cells' (prod_mem_cells hb)
      (mul_mem_ideal_of_mem_cells (whisk_mem_ideal l r h) (prod_mem_cells ha)))
  rw [e, ← hctx]
  rcases exists_fewer v hw with ⟨rfl, rfl, ew⟩ | ⟨b, hb', h⟩
  · have h₀ : layerProd K w.1 - (power v 10 + power v 8 + power v 2 + 1 + power v (-2) +
        power v (-8) + power v (-10)) • layerProd K [] ∈ relSpan (singleRelations v) [] [] :=
      mem_ideal_of_mem (.inr (ew ▸ Relation.loop)) (sub_mem (prod_mem_cells w.2)
        (Submodule.smul_mem _ _ (one_mem_cells () _)))
    have h₁ := hrel h₀
    rw [map_sub, map_smul] at h₁
    have h₂ : ctx (layerProd K []) ∈ good n := by
      rw [hctx]
      have hz : singleSignature.IsWeb s t (below ++ whiskLayers l r [] ++ above) := hweb rfl
      refine ihm _ ?_ ⟨_, hz⟩ ?_ rfl
      · have e₁ := loopWeight_loop (t := t) (c := ()) (above := above) hb
        have e₂ : 1 ≤ loopWeight s t (below ++ above) := by
          simpa [whiskLayers] using one_le_loopWeight hz
        have e₃ : loopWeight s t x.1 = 2 * loopWeight s t (below ++ above) := by
          rw [hi.loopWeight_eq, e, ew]
          exact e₁
        have e₄ : below ++ whiskLayers l r [] ++ above = below ++ above := by simp [whiskLayers]
        show (loopWeight s t (below ++ whiskLayers l r [] ++ above)).natAbs < m
        rw [← hm, e₃, Int.natAbs_mul, e₄, show Int.natAbs 2 = 2 from rfl]
        omega
      · rw [hcount, ew]
        simp [numVertices, whiskLayers, Piece.numVertices, loopLayers]
    simpa only [sub_add_cancel] using add_mem h₁ (Submodule.smul_mem _ (power v 10 + power v 8 +
      power v 2 + 1 + power v (-2) + power v (-8) + power v (-10)) h₂)
  · have hle : fewer K s' t' (numVertices w.1) ≤ (good n).comap ctx := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨z, hz, rfl⟩
      have hlt : numVertices (below ++ whiskLayers l r z.1 ++ above) < n := by
        have : numVertices z.1 < numVertices w.1 := hz
        rw [numVertices_append, numVertices_append, numVertices_whiskLayers]
        omega
      rw [SetLike.mem_coe, Submodule.mem_comap, hctx]
      exact mono hlt.le (ihn _ hlt _ ⟨_, hweb z.2⟩ rfl rfl)
    have h₀ := hrel (mem_ideal_of_mem (.inr h) (sub_mem (prod_mem_cells w.2) (fewer_le hb')))
    rw [map_sub] at h₀
    simpa using add_mem h₀ (hle hb')

end FurtherTheory.G2Spider
