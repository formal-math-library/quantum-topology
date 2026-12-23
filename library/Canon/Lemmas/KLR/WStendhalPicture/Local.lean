import Canon.Lemmas.SharedLemmasB.StendhalQuotient
import Canon.Lemmas.KLR.WStendhalPicture.Action
import Canon.Lemmas.KLR.WStendhalPicture.Relations

/-!
# The local relations of drawn `w`-Stendhal diagrams

The local relations of Stendhal diagrams inside drawn `w`-Stendhal diagrams are those inside the
stacks of their crossings and dots.

## Main results

* `KLR.WStendhalPicture.mem_insertions_iff`: putting pictures on top of Stendhal diagrams and under
  them, as a linear map.
* `KLR.WStendhalPicture.spanEquiv_mem_of_localRelations`, `KLR.WStendhalPicture.toSpan_mem_of_rel`:
  the local relations of pictures and those of stacks.
-/

universe u v

noncomputable section

namespace KLR

open FloerLinks.Webster (composeSpan relabelPiece)
open StendhalDiagramAlgebra (LocalRel toStendhal)
open WStendhalDiagram (Piece localRelationSpan inversions toSpan)

/-- Linear maps on the combinations of drawn Stendhal diagrams are equal if they agree on the
diagrams. -/
theorem StendhalPicture.linearMap_ext {I : Type u} {k : Type v} [CommRing k] {l : ℕ}
    {lam : Fin l → I → ℕ} {ν : Multiset I} {M : Type*} [AddCommMonoid M] [Module k M]
    {φ ψ : DrawnAlgebra k lam ν →ₗ[k] M} (h : ∀ S, φ (draw k S) = ψ (draw k S)) : φ = ψ :=
  CategoryAlgebra.linearMap_ext fun {s t} f => by
    obtain ⟨S, hs, ht⟩ := f
    obtain rfl : ⟨S.triple 0⟩ = s := PictureCat.ext hs
    obtain rfl : ⟨S.triple 1⟩ = t := PictureCat.ext ht
    exact h S

namespace WStendhalPicture

variable {I : Type u} {k : Type v} [CommRing k] {Q : I → I → MvPolynomial (Fin 2) k} {l : ℕ}
  {lam lam₁ : Fin l → I → ℕ} {w : Equiv.Perm (Fin l)} {ν : Multiset I}

section Insert

variable {σ τ : Equiv.Perm (Fin l)} (hlen : inversions (τ * σ) = inversions σ + inversions τ)
  (U : WStendhalPicture lam σ ν) (V : WStendhalPicture (lam ∘ ⇑σ⁻¹) τ ν)

/-- The combination of `w`-Stendhal diagrams that arises by putting `U` on top of the diagrams of a
combination and `V` under them. -/
def insertMap :
    StendhalPicture.DrawnAlgebra k (lam ∘ ⇑σ⁻¹) ν →ₗ[k] WStendhalModule k lam (τ * σ) ν :=
  composeSpan hlen (spanEquiv k lam σ ν (draw k U)) ∘ₗ
    LinearMap.applyₗ (spanEquiv k (lam ∘ ⇑σ⁻¹) τ ν (draw k V)) ∘ₗ
      (WStendhalModule.topAction k (lam ∘ ⇑σ⁻¹) τ ν).toLinearMap ∘ₗ
        (StendhalPicture.equivBlock k (lam ∘ ⇑σ⁻¹) ν).toLinearMap

variable {U V}

/-- The value on a picture that fits between the two pictures. -/
theorem HasLayers.insertMap_draw {P : WStendhalPicture lam (τ * σ) ν}
    {S : StendhalPicture (lam ∘ ⇑σ⁻¹) ν} (h : P.HasLayers U S.toWPicture V) :
    insertMap hlen U V (S.draw k) = spanEquiv k lam (τ * σ) ν (draw k P) := by
  obtain ⟨x, M, hM, hP⟩ := h
  obtain rfl : x = τ := hM.perm_eq.2.trans (mul_one τ)
  exact (congrArg _ (topAction_spanEquiv hM)).trans hP.composeSpan_eq

/-- The value on a picture that does not fit between the two pictures. -/
theorem insertMap_draw_eq_zero {S : StendhalPicture (lam ∘ ⇑σ⁻¹) ν}
    (h : ∀ P : WStendhalPicture lam (τ * σ) ν, ¬ P.HasLayers U S.toWPicture V) :
    insertMap hlen U V (S.draw k) = 0 := by
  by_cases hM : ∃ M : WStendhalPicture (lam ∘ ⇑σ⁻¹) τ ν, M.IsStack S.toWPicture V
  · obtain ⟨M, hM⟩ := hM
    exact (congrArg _ (topAction_spanEquiv hM)).trans
      (composeSpan_eq_zero hlen fun P hP => h P ⟨τ, M, hM, hP⟩)
  · exact (congrArg (composeSpan hlen (spanEquiv k lam σ ν (draw k U)))
      (topAction_spanEquiv_eq_zero fun M h => hM ⟨M, h⟩)).trans (map_zero _)

/-- Putting pictures on top of a combination and under it is a map. -/
theorem mem_insertions_iff {y : StendhalPicture.DrawnAlgebra k (lam ∘ ⇑σ⁻¹) ν}
    {x : Span k lam (τ * σ) ν} : (y, x) ∈ insertions k (lam ∘ ⇑σ⁻¹) (τ * σ) U V ↔
      spanEquiv k lam (τ * σ) ν x = insertMap hlen U V y := by
  constructor
  · refine Submodule.span_induction (p := fun (p : _ × Span k lam (τ * σ) ν) _ =>
      spanEquiv k lam (τ * σ) ν p.2 = insertMap hlen U V p.1) ?_ ?_ ?_ ?_
    · rintro _ (⟨S, P, h, rfl⟩ | ⟨S, h, rfl⟩)
      · exact (h.insertMap_draw hlen).symm
      · exact (map_zero _).trans (insertMap_draw_eq_zero hlen h).symm
    · simp
    · intro p q _ _ hp hq
      simp only [Prod.fst_add, Prod.snd_add, map_add, hp, hq]
    · intro c p _ hp
      simp only [Prod.smul_fst, Prod.smul_snd, map_smul, hp]
  · intro h
    obtain rfl : x = (spanEquiv k lam (τ * σ) ν).symm (insertMap hlen U V y) := by
      rw [← h, LinearEquiv.symm_apply_apply]
    let N := insertions k (lam ∘ ⇑σ⁻¹) (τ * σ) U V
    refine (Submodule.Quotient.mk_eq_zero N).1 (LinearMap.congr_fun (f := N.mkQ ∘ₗ
      LinearMap.id.prod ((spanEquiv k lam (τ * σ) ν).symm.toLinearMap ∘ₗ insertMap hlen U V))
        (g := 0) (StendhalPicture.linearMap_ext fun S => (Submodule.Quotient.mk_eq_zero N).2 ?_) y)
    by_cases hS : ∃ P : WStendhalPicture lam (τ * σ) ν, P.HasLayers U S.toWPicture V
    · obtain ⟨P, hP⟩ := hS
      refine Submodule.subset_span (Or.inl ⟨S, P, hP, Prod.ext rfl ?_⟩)
      exact (LinearEquiv.symm_apply_eq _).2 (hP.insertMap_draw hlen)
    · rw [not_exists] at hS
      refine Submodule.subset_span (Or.inr ⟨S, hS, Prod.ext rfl ?_⟩)
      exact (LinearEquiv.symm_apply_eq _).2
        ((insertMap_draw_eq_zero hlen hS).trans (map_zero _).symm)

/-- Words in the generating diagrams between two pictures, as lists of pieces. -/
theorem insertMap_drawWord {E D : List (Piece lam ν)} (hU : U.HasStack E) (hV : V.HasStack D)
    (p : FreeAlgebra k (StendhalAlgebra.Gen (lam ∘ ⇑σ⁻¹) ν)) :
    insertMap hlen U V (StendhalPicture.drawWord k p) = toSpan (τ * σ)
      (WStendhalDiagram.prepend E ((U.row 1).triple U.label) (WStendhalDiagram.rawWord p
        (Finsupp.single ((V.row 0).triple V.label, D, (V.row 1).triple V.label) 1))) := by
  have h1 : WStendhalModule.topAction k (lam ∘ ⇑σ⁻¹) τ ν (StendhalPicture.equivBlock k _ ν
      (StendhalPicture.drawWord k p)) (spanEquiv k (lam ∘ ⇑σ⁻¹) τ ν (draw k V)) =
        toSpan τ (WStendhalDiagram.rawWord p (Finsupp.single ((V.row 0).triple V.label,
          D.map (relabelPiece _), (V.row 1).triple V.label) 1)) := by
    rw [StendhalPicture.equivBlock_drawWord, (hV.relabel (lam₂ := lam ∘ ⇑σ⁻¹)).spanEquiv_draw,
      ← WStendhalDiagram.top_toSpan]
    exact LinearMap.congr_fun (RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _) _
  refine (congrArg (composeSpan hlen (spanEquiv k lam σ ν (draw k U))) h1).trans ?_
  rw [hU.spanEquiv_draw, WStendhalDiagram.toSpan_of hU.isStack.1 hU.isStack.2,
    FloerLinks.Webster.composeSpan_toSpan_right, FloerLinks.Webster.overRaw,
    LinearMap.comp_apply, FloerLinks.Webster.relabelRaw_rawWord,
    FloerLinks.Webster.relabelRaw_single, List.map_map]
  have e : relabelPiece lam ∘ relabelPiece (lam ∘ ⇑σ⁻¹) = (id : Piece lam ν → Piece lam ν) :=
    funext FloerLinks.Webster.relabelPiece_relabelPiece
  rw [e, List.map_id]
  rfl

end Insert

/-- The local relations inside pictures hold. -/
theorem spanEquiv_mem_of_localRelations {x : Span k lam w ν} (hx : x ∈ localRelations Q lam w ν) :
    spanEquiv k lam w ν x ∈ localRelationSpan Q lam w ν := by
  obtain ⟨lam₁, lam₂, u, v, U, V, y, hy, hx⟩ := hx
  by_cases h : ∃ (S : StendhalPicture lam₁ ν) (P : WStendhalPicture lam w ν),
    P.HasLayers U S.toWPicture V
  · obtain ⟨S, P, x', M, hM, hP⟩ := h
    obtain rfl : lam₂ = lam₁ := hM.perm_eq.1
    obtain rfl : x' = v := hM.perm_eq.2.trans (mul_one v)
    obtain rfl := hP.perm_eq.1
    obtain rfl := hP.perm_eq.2
    rw [(mem_insertions_iff hP.inversions_mul).1 hx]
    refine FloerLinks.Webster.composeSpan_localRelation_right hP.inversions_mul Q _ ?_
    refine (Submodule.Quotient.mk_eq_zero _).1 ?_
    refine (SharedLemmasB.StendhalQuotient.mk_topAction (Q := Q) _ _).trans ?_
    obtain ⟨p, q, hpq, rfl⟩ := hy
    have e : toStendhal k _ Q (StendhalPicture.equivBlock k _ ν
        (StendhalPicture.drawWord k p - StendhalPicture.drawWord k q)) = 0 := by
      rw [map_sub, StendhalPicture.equivBlock_drawWord, StendhalPicture.equivBlock_drawWord,
        map_sub, StendhalDiagramAlgebra.toStendhal_mk, StendhalDiagramAlgebra.toStendhal_mk,
        StendhalDiagramAlgebra.stendhal_mk_localRel _ _ hpq, sub_self]
    refine (LinearMap.congr_fun (congrArg _ e) _).trans ?_
    rw [map_zero, LinearMap.zero_apply]
  · have hle : insertions k lam₁ w U V ≤ LinearMap.ker (LinearMap.snd k _ _) := by
      refine Submodule.span_le.2 ?_
      rintro _ (⟨S, P, hP, rfl⟩ | ⟨S, -, rfl⟩)
      exacts [(h ⟨S, P, hP⟩).elim, rfl]
    rw [show x = 0 from hle hx, map_zero]
    exact zero_mem _

/-- Words in the generating diagrams put diagrams without crossings of red strands on a list of
pieces. -/
theorem rawWord_mem (a b : StendhalTriple lam ν) (D : List (Piece lam ν))
    (p : FreeAlgebra k (StendhalAlgebra.Gen lam₁ ν)) :
    WStendhalDiagram.rawWord p (Finsupp.single (a, D, b) 1) ∈ Submodule.span k
      {y | ∃ (E : List (StendhalDiagram.Piece lam ν)) (c : StendhalTriple lam ν),
        WStendhalDiagram.IsStack (E.map Sum.inl) b c ∧
          Finsupp.single (a, E.map Sum.inl ++ D, c) (1 : k) = y} := by
  classical
  refine WStendhalDiagram.le_comap_lift _ _ (fun g => Submodule.span_le.2 ?_) p
    (Submodule.subset_span ⟨[], b, rfl, rfl⟩)
  rintro _ ⟨E, c, hE, rfl⟩
  refine (SetLike.mem_coe.trans Submodule.mem_comap).2 ?_
  rw [WStendhalDiagram.rawGen, Finsupp.linearCombination_single, one_smul]
  split_ifs with h
  · obtain rfl := h
    refine Submodule.subset_span ⟨WStendhalDiagram.genPieces lam g ++ E,
      (StendhalAlgebra.genTop g).relabel lam, ?_, ?_⟩
    · rw [List.map_append]
      exact (WStendhalDiagram.isStack_genPieces lam g).append hE
    · rw [List.map_append, List.append_assoc]
  · exact zero_mem _

/-- Related words in the generating diagrams are equal diagrams or the two sides of a local
relation. -/
theorem mk_eq_or_localRel {p q : FreeAlgebra k (StendhalAlgebra.Gen lam ν)}
    (h : StendhalAlgebra.Rel Q lam ν p q) :
    StendhalDiagramAlgebra.mk k lam p = StendhalDiagramAlgebra.mk k lam q ∨ LocalRel Q lam p q := by
  rcases h with h | h | h | h
  · exact Or.inl (StendhalDiagramAlgebra.mk_idemRel k lam h)
  · by_cases hd : StendhalAlgebra.DotRedRel p q
    · exact Or.inr (Or.inr (Or.inr hd))
    · exact Or.inl (StendhalDiagramAlgebra.mk_isotopyRel k lam h hd)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))

/-- Putting lists of pieces on top of words in the generating diagrams and under them gives zero, or
it is putting pictures there. -/
theorem exists_mem_insertions_iff {σ : Equiv.Perm (Fin l)} {E : List (Piece lam ν)}
    (hσ : WStendhalDiagram.redPerm E = σ⁻¹) (t : StendhalTriple lam ν)
    (z : WStendhalDiagram.Raw lam ν) :
    (∀ p : FreeAlgebra k (StendhalAlgebra.Gen (lam ∘ ⇑σ⁻¹) ν), toSpan w
      (WStendhalDiagram.prepend E t (WStendhalDiagram.rawWord p (Finsupp.single z 1))) = 0) ∨
    ∃ (τ : Equiv.Perm (Fin l)) (U : WStendhalPicture lam σ ν)
      (V : WStendhalPicture (lam ∘ ⇑σ⁻¹) τ ν),
      ∀ (p : FreeAlgebra k (StendhalAlgebra.Gen (lam ∘ ⇑σ⁻¹) ν)) (x : Span k lam w ν),
        (StendhalPicture.drawWord k p, x) ∈ insertions k (lam ∘ ⇑σ⁻¹) w U V ↔
          spanEquiv k lam w ν x = toSpan w (WStendhalDiagram.prepend E t
            (WStendhalDiagram.rawWord p (Finsupp.single z 1))) := by
  classical
  obtain ⟨a, D, b⟩ := z
  by_cases hv : ∃ (F : List (StendhalDiagram.Piece lam ν)) (c : StendhalTriple lam ν),
      WStendhalDiagram.IsStack (F.map Sum.inl) b c ∧ toSpan (k := k) w
        (WStendhalDiagram.prepend E t (Finsupp.single (a, F.map Sum.inl ++ D, c) 1)) ≠ 0
  · obtain ⟨F, c, hF, hne⟩ := hv
    rw [WStendhalDiagram.prepend, Finsupp.linearCombination_single, one_smul] at hne
    have hE : WStendhalDiagram.IsStack E c t := by
      by_contra h
      exact hne (by rw [if_neg h, map_zero])
    rw [if_pos hE] at hne
    obtain ⟨h1, h2⟩ := not_imp_comm.1 WStendhalDiagram.toSpan_of_not hne
    obtain ⟨h3, h4⟩ := h2.of_append h1
    rw [hσ, inv_inv] at h3
    have hD : WStendhalDiagram.IsStack D a b :=
      (FloerLinks.Webster.isStack_append_iff_right hF).1
        ((FloerLinks.Webster.isStack_append_iff_right hE).1 h1)
    generalize (WStendhalDiagram.redPerm (F.map Sum.inl ++ D))⁻¹ = τ at h4
    obtain rfl : w = τ * σ := by
      rw [← inv_inv w, ← h2.1, WStendhalDiagram.redPerm_append, hσ, h4.1, ← mul_inv_rev, inv_inv]
    have hlen : inversions (τ * σ) = inversions σ + inversions τ := by
      rw [← h2.2, List.map_append, List.sum_append, h3.2, h4.2]
    obtain ⟨U, hU, -, rfl⟩ := exists_hasStack_eq (lam := lam) hE h3
    obtain ⟨V, hV, rfl, rfl⟩ := exists_hasStack_eq (lam := lam ∘ ⇑σ⁻¹) hD h4.of_black_append
    refine Or.inr ⟨τ, U, V, fun p x => ?_⟩
    rw [mem_insertions_iff hlen, insertMap_drawWord hlen hU hV]
  · refine Or.inl fun p => ?_
    have hle : Submodule.span k {y | ∃ (E : List (StendhalDiagram.Piece lam ν))
        (c : StendhalTriple lam ν), WStendhalDiagram.IsStack (E.map Sum.inl) b c ∧
          Finsupp.single (a, E.map Sum.inl ++ D, c) (1 : k) = y} ≤
        LinearMap.ker (toSpan w ∘ₗ WStendhalDiagram.prepend E t) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨F, c, hF, rfl⟩
      by_contra h
      exact hv ⟨F, c, hF, h⟩
    exact hle (rawWord_mem a b D p)

/-- Every local relation inside a stack is one inside pictures. -/
theorem toSpan_mem_of_rel {σ : Equiv.Perm (Fin l)} {E : List (Piece lam ν)}
    (hσ : WStendhalDiagram.redPerm E = σ⁻¹) (t : StendhalTriple lam ν)
    (z : WStendhalDiagram.Raw lam ν) {p q : FreeAlgebra k (StendhalAlgebra.Gen (lam ∘ ⇑σ⁻¹) ν)}
    (h : StendhalAlgebra.Rel Q (lam ∘ ⇑σ⁻¹) ν p q) :
    toSpan w (WStendhalDiagram.prepend E t ((WStendhalDiagram.rawWord p -
      WStendhalDiagram.rawWord q : Module.End k _) (Finsupp.single z 1))) ∈
        (Submodule.span k (localRelations Q lam w ν)).map (spanEquiv k lam w ν).toLinearMap := by
  rw [← map_sub (WStendhalDiagram.rawWord (k := k) (lam := lam) (ν := ν))]
  obtain h0 | ⟨τ, U, V, hUV⟩ := exists_mem_insertions_iff (k := k) (w := w) hσ t z
  · rw [h0]
    exact zero_mem _
  · obtain ⟨x, hx⟩ := (spanEquiv k lam w ν).surjective (toSpan w (WStendhalDiagram.prepend E t
      (WStendhalDiagram.rawWord (p - q) (Finsupp.single z 1))))
    rw [← hx]
    refine ⟨x, ?_, rfl⟩
    have h1 := (hUV (p - q) x).2 hx
    obtain h | h := mk_eq_or_localRel h
    · have h2 : StendhalPicture.drawWord k (p - q) = StendhalPicture.drawWord k 0 := by
        refine (StendhalPicture.equivBlock k _ ν).injective ?_
        rw [StendhalPicture.equivBlock_drawWord, StendhalPicture.equivBlock_drawWord, map_sub, h,
          sub_self, map_zero]
      rw [h2, hUV, map_zero, LinearMap.zero_apply, map_zero, map_zero,
        LinearEquiv.map_eq_zero_iff] at h1
      rw [h1]
      exact zero_mem _
    · refine Submodule.subset_span ⟨_, _, σ, τ, U, V, _, ⟨p, q, h, rfl⟩, ?_⟩
      rwa [← map_sub]

end WStendhalPicture

end KLR
