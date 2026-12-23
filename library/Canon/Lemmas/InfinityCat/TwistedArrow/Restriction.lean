import Canon.AlgebraicTopology.Quasicategory.ObjectClassifier
import Canon.Lemmas.InfinityCat.TwistedArrow.Box
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# Twisted arrows of the total space of a right fibration

For a right fibration `r : R ⟶ C` a twisted arrow of `R` is, up to a contractible choice, a
twisted arrow of `C` with a lift of its target: the comparison map is a trivial fibration.  A
lifting problem against `∂Δ[n]` is one for `r` along the box of the boundary without the first
half, and that inclusion lifts against right fibrations, by toggling the second copy of the top
vertex met in the first half.

See more: Lurie, *Higher algebra*, the proof of Proposition 5.2.1.10.

## Main results

* `SSet.TwistedArrow.rlp_comparison`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace SSet.TwistedArrow

open SimplexCategory

/-- Lying over the boundary means avoiding both copies of some vertex. -/
lemma mem_box_boundary_iff {n : ℕ} {d : SimplexCategoryᵒᵖ}
    (y : (Δ[(edgewise.obj ⦋n⦌).len] : SSet.{u}).obj d) :
    y ∈ (box (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex) False).obj d ↔
      (∀ i, ∃ a, rightCopy (m := ⦋n⦌) a = stdSimplex.asOrderHom y i) ∨
      ∃ a, ∀ i, stdSimplex.asOrderHom y i ≠ leftCopy (m := ⦋n⦌) a ∧
        stdSimplex.asOrderHom y i ≠ rightCopy (m := ⦋n⦌) a := by
  refine ⟨?_, ?_⟩
  · rintro (⟨h, -⟩ | h | ⟨l, f, -, hA, h⟩)
    · exact h.elim
    · exact Or.inl h
    · obtain ⟨a, ha⟩ := (mem_boundary_iff_notMem_range (d := l.len) _).1 hA
      exact Or.inr ⟨a, fun i => ⟨fun e => ha ⟨_, (h i a (Or.inl e.symm)).choose_spec⟩,
        fun e => ha ⟨_, (h i a (Or.inr e.symm)).choose_spec⟩⟩⟩
  · rintro (h | ⟨a, h⟩)
    · exact Or.inr (Or.inl h)
    obtain _ | m := n
    · obtain ⟨b, hb⟩ | ⟨b, hb⟩ := exists_copy (m := ⦋0⦌) (stdSimplex.asOrderHom y 0)
      · exact absurd (hb.symm.trans (congrArg leftCopy (Subsingleton.elim (α := Fin 1) b a))) (h 0).1
      · exact absurd (hb.symm.trans (congrArg rightCopy (Subsingleton.elim (α := Fin 1) b a))) (h 0).2
    · refine Or.inr (Or.inr ⟨_, δ a, strictMono_δ a, ?_, fun i c hc => ?_⟩)
      · exact (mem_boundary_iff_notMem_range (d := m) _).2
          ⟨a, fun ⟨e, he⟩ => Fin.succAbove_ne a e he⟩
      · obtain rfl | ⟨e, rfl⟩ := Fin.eq_self_or_eq_succAbove a c
        · exact (hc.elim (fun he => (h i).1 he.symm) fun he => (h i).2 he.symm).elim
        · exact ⟨e, rfl⟩

open scoped Classical in
/-- The top vertex of which a vertex set contains the first copy. -/
noncomputable def topLevel (n : ℕ) (s : Finset (Fin ((edgewise.obj ⦋n⦌).len + 1))) :
    Fin (n + 1) :=
  if h : (Finset.univ.filter fun a => leftCopy (m := ⦋n⦌) a ∈ s).Nonempty then
    (Finset.univ.filter fun a => leftCopy (m := ⦋n⦌) a ∈ s).max' h
  else 0

/-- The top vertex is met in the first half and bounds the vertices met there. -/
lemma topLevel_spec {n : ℕ} {s : Finset (Fin ((edgewise.obj ⦋n⦌).len + 1))}
    (h : ∃ a, leftCopy (m := ⦋n⦌) a ∈ s) :
    leftCopy (m := ⦋n⦌) (topLevel n s) ∈ s ∧
      ∀ a, leftCopy (m := ⦋n⦌) a ∈ s → a ≤ topLevel n s := by
  classical
  obtain ⟨a, ha⟩ := h
  have hne : (Finset.univ.filter fun a => leftCopy (m := ⦋n⦌) a ∈ s).Nonempty :=
    ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, ha⟩⟩
  rw [topLevel, dif_pos hne]
  exact ⟨(Finset.mem_filter.1 (Finset.max'_mem _ hne)).2,
    fun b hb => Finset.le_max' _ b (Finset.mem_filter.2 ⟨Finset.mem_univ _, hb⟩)⟩

/-- The top vertex depends only on the first half. -/
lemma topLevel_congr {n : ℕ} {s t : Finset (Fin ((edgewise.obj ⦋n⦌).len + 1))}
    (h : ∀ a, leftCopy (m := ⦋n⦌) a ∈ s ↔ leftCopy (m := ⦋n⦌) a ∈ t) :
    topLevel n s = topLevel n t := by
  classical
  simp only [topLevel, Finset.filter_congr (fun a _ => h a)]

/-- The toggle data of the box of a boundary without the first half. -/
noncomputable def boundaryToggle (n : ℕ) :
    Toggle (box (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex) False) where
  Missing s := (∃ a, leftCopy (m := ⦋n⦌) a ∈ s) ∧
    ∀ a, leftCopy (m := ⦋n⦌) a ∈ s ∨ rightCopy (m := ⦋n⦌) a ∈ s
  pivot s := rightCopy (m := ⦋n⦌) (topLevel n s)
  rank s := topLevel n s
  missing_iff {d} x _ := by
    rw [mem_box_boundary_iff]
    constructor
    · rintro ⟨⟨a, ha⟩, h⟩ (hR | ⟨c, hC⟩)
      · obtain ⟨i, hi⟩ := stdSimplex.mem_vertexSet.1 ha
        obtain ⟨b', hb'⟩ := hR i
        exact (leftCopy_lt_rightCopy a b').ne' (hb'.trans hi)
      · rcases h c with h' | h' <;> obtain ⟨i, hi⟩ := stdSimplex.mem_vertexSet.1 h'
        · exact (hC i).1 hi
        · exact (hC i).2 hi
    · intro h
      refine ⟨?_, fun a => ?_⟩
      · by_contra h'
        refine h (Or.inl fun i => ?_)
        rcases exists_copy (m := ⦋n⦌) (x i) with ⟨a, ha⟩ | ha
        · exact absurd ⟨a, stdSimplex.mem_vertexSet.2 ⟨i, ha.symm⟩⟩ h'
        · exact ha
      · by_contra h'
        rw [not_or] at h'
        exact h (Or.inr ⟨a, fun i => ⟨fun e => h'.1 (stdSimplex.mem_vertexSet.2 ⟨i, e⟩),
          fun e => h'.2 (stdSimplex.mem_vertexSet.2 ⟨i, e⟩)⟩⟩)
  insert_mem {s} hs hp := by
    obtain ⟨⟨a, ha⟩, h⟩ := hs
    exact ⟨⟨⟨a, Finset.mem_insert_of_mem ha⟩, fun c =>
      (h c).imp Finset.mem_insert_of_mem Finset.mem_insert_of_mem⟩,
      congrArg rightCopy (topLevel_congr fun c =>
        ⟨fun hc => (Finset.mem_insert.1 hc).resolve_left (leftCopy_lt_rightCopy _ _).ne,
          Finset.mem_insert_of_mem⟩)⟩
  erase_mem {s} hs hp := by
    obtain ⟨ht, h⟩ := hs
    refine ⟨⟨⟨_, Finset.mem_erase.2 ⟨(leftCopy_lt_rightCopy _ _).ne, (topLevel_spec ht).1⟩⟩,
      fun c => ?_⟩, congrArg rightCopy (topLevel_congr fun c => ⟨Finset.mem_of_mem_erase,
        fun hc => Finset.mem_erase.2 ⟨(leftCopy_lt_rightCopy _ _).ne, hc⟩⟩)⟩
    obtain rfl | hc := eq_or_ne c (topLevel n s)
    · exact Or.inl (Finset.mem_erase.2 ⟨(leftCopy_lt_rightCopy _ _).ne, (topLevel_spec ht).1⟩)
    · exact (h c).imp (fun h' => Finset.mem_erase.2 ⟨(leftCopy_lt_rightCopy _ _).ne, h'⟩)
        (fun h' => Finset.mem_erase.2 ⟨fun e => hc (rightCopy_injective e), h'⟩)
  exists_lt {s} hs := ⟨_, (topLevel_spec hs.1).1, leftCopy_lt_rightCopy _ _⟩
  rank_lt {s t} hs ht hps hpt hne hc hsub := by
    have hts : rightCopy (m := ⦋n⦌) (topLevel n t) ∈ s := by
      by_contra h
      refine hne (Finset.eq_of_subset_of_card_le (fun j hj => ?_) hc.symm.le)
      exact (Finset.mem_insert.1 (hsub hj)).resolve_left fun e => h (e ▸ hj)
    have hle : topLevel n s ≤ topLevel n t :=
      (topLevel_spec ht.1).2 _ ((Finset.mem_insert.1 (hsub (topLevel_spec hs.1).1)).resolve_left
        (leftCopy_lt_rightCopy _ _).ne)
    exact hle.lt_of_ne fun e => hps (e ▸ hts)

/-- For a right fibration `r`, a twisted arrow of the total space is a twisted arrow of the base
with a lift of its target, up to a trivial fibration. -/
theorem rlp_comparison {R C P : SSet.{u}} {r : R ⟶ C} (hr : InfinityCat.IsRightFibration r)
    {p₁ : P ⟶ R} {p₂ : P ⟶ edgewiseSubdivision.obj C}
    (h : IsPullback p₁ p₂ r (C.twistedDiagonal ≫ snd _ _))
    (φ : edgewiseSubdivision.obj R ⟶ P) (hφ₁ : φ ≫ p₁ = R.twistedDiagonal ≫ snd _ _)
    (hφ₂ : φ ≫ p₂ = edgewiseSubdivision.map r) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp φ := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {a b} sq => ?_⟩
  let bR : R.obj (op ⦋n⦌) := yonedaEquiv (b ≫ p₁)
  let τ : C.obj (op (edgewise.obj ⦋n⦌)) := (yonedaEquiv (b ≫ p₂) : (edgewiseSubdivision.obj C) _⦋n⦌)
  have w₁ : a ≫ R.twistedDiagonal ≫ snd _ _ = ∂Δ[n].ι ≫ b ≫ p₁ := by
    rw [← hφ₁, ← Category.assoc, sq.w, Category.assoc]
  have w₂ : a ≫ edgewiseSubdivision.map r = ∂Δ[n].ι ≫ b ≫ p₂ := by
    rw [← hφ₂, ← Category.assoc, sq.w, Category.assoc]
  have hb₁ : ∀ {l : SimplexCategory} (f : l ⟶ ⦋n⦌),
      (b ≫ p₁).app (op l) (stdSimplex.objEquiv.symm f) = R.map f.op bR := fun {l} f =>
    (congrArg (fun w => (b ≫ p₁).app (op l) (stdSimplex.objEquiv.symm w))
      (Category.comp_id f).symm).trans
      (NatTrans.naturality_apply (b ≫ p₁) f.op (stdSimplex.objEquiv.symm (𝟙 _)))
  have hb₂ : ∀ {l : SimplexCategory} (f : l ⟶ ⦋n⦌),
      (b ≫ p₂).app (op l) (stdSimplex.objEquiv.symm f) =
        (show (edgewiseSubdivision.obj C).obj (op l) from C.map (edgewise.map f).op τ) :=
    fun {l} f =>
    (congrArg (fun w => (b ≫ p₂).app (op l) (stdSimplex.objEquiv.symm w))
      (Category.comp_id f).symm).trans
      (NatTrans.naturality_apply (b ≫ p₂) f.op (stdSimplex.objEquiv.symm (𝟙 _)))
  have hbase : r.app _ bR = C.map (AugmentedSimplexCategory.inr' ⦋n⦌ ⦋n⦌).op τ :=
    congrArg (fun ψ : Δ[n] ⟶ C => yonedaEquiv ψ)
      (show (b ≫ p₁) ≫ r = (b ≫ p₂) ≫ C.twistedDiagonal ≫ snd _ _ by
        rw [Category.assoc, Category.assoc, h.w])
  obtain ⟨F, hF⟩ := exists_boxMap (X := R) (a := a) (bL := bR) (bR := bR) (left := False)
    (fun hl => hl.elim) (fun l f hA =>
      (congrArg (fun ψ : (∂Δ[n] : SSet.{u}) ⟶ R => ψ.app (op l) ⟨_, hA⟩) w₁).trans (hb₁ f))
  have hFr : F ≫ r = (box ∂Δ[n] False).ι ≫ yonedaEquiv.symm τ := by
    ext d y
    obtain ⟨v, hv⟩ := exists_isValue (a := a) (bL := bR) (bR := bR) y.1 y.2
    change r.app d (F.app d y) = C.map (stdSimplex.objEquiv y.1).op τ
    rw [hF d y v hv]
    rcases hv with ⟨l, f, hf, hA, z, hz, rfl⟩ | ⟨hl, -⟩ | ⟨z, hz, rfl⟩
    · rw [← hz]
      refine (NatTrans.naturality_apply r z.op _).trans ?_
      refine Eq.trans ?_ (map_comp_op C _ _ _).symm
      exact congrArg (C.map z.op)
        ((congrArg (fun ψ : (∂Δ[n] : SSet.{u}) ⟶ edgewiseSubdivision.obj C =>
          ψ.app (op l) ⟨_, hA⟩) w₂).trans (hb₂ f))
    · exact hl.elim
    · rw [← hz]
      refine (NatTrans.naturality_apply r z.op _).trans ?_
      exact (congrArg (C.map z.op) hbase).trans (map_comp_op C _ _ _).symm
  obtain ⟨G, hG, hG'⟩ := (boundaryToggle.{u} n).exists_lift_of_isRightFibration hr F
    (yonedaEquiv.symm τ) hFr
  let σ : R.obj (op (edgewise.obj ⦋n⦌)) := yonedaEquiv G
  refine ⟨⟨{ l := (yonedaEquiv (X := edgewiseSubdivision.obj R)).symm σ,
             fac_left := ?_, fac_right := ?_ }⟩⟩
  · obtain _ | m := n
    · exact boundary.hom_ext₀
    refine boundary.hom_ext fun j => yonedaEquiv.injective ?_
    have hj : stdSimplex.objEquiv.symm (δ j) ∈
        (∂Δ[m + 1] : (Δ[m + 1] : SSet.{u}).Subcomplex).obj (op ⦋m⦌) :=
      (mem_boundary_iff_notMem_range (d := m) _).2
        ⟨j, fun ⟨e, he⟩ => Fin.succAbove_ne j e he⟩
    change R.map (edgewise.map (𝟙 ⦋m⦌ ≫ δ j)).op σ =
      a.app (op ⦋m⦌) ⟨stdSimplex.objEquiv.symm (𝟙 ⦋m⦌ ≫ δ j), _⟩
    simp only [Category.id_comp]
    refine (map_eq_of_extension hG (edgewise.map (δ j)) (Or.inr (Or.inr ⟨_, δ j, strictMono_δ j,
      hj, fun i c hc => exists_of_comp_edgewise_map (δ j) (𝟙 _) i hc⟩))).trans ?_
    exact hF _ _ _ (Or.inl ⟨_, δ j, strictMono_δ j, hj, 𝟙 _,
      (Category.id_comp _).trans ((stdSimplex.objEquiv.{u}).apply_symm_apply _).symm,
      (Functor.map_id_apply R _ _).symm⟩)
  · apply h.hom_ext <;> rw [Category.assoc] <;> apply yonedaEquiv.injective
    · rw [hφ₁, yonedaEquiv_comp]
      refine (congrArg ((R.twistedDiagonal ≫ snd _ _).app _)
        ((yonedaEquiv (X := edgewiseSubdivision.obj R)).apply_symm_apply _)).trans ?_
      change R.map (AugmentedSimplexCategory.inr' ⦋n⦌ ⦋n⦌).op σ = bR
      refine (map_eq_of_extension hG _ (Or.inr (Or.inl fun i => ⟨i, rfl⟩))).trans ?_
      exact hF _ _ _ (Or.inr (Or.inr ⟨𝟙 _,
        (Category.id_comp _).trans ((stdSimplex.objEquiv.{u}).apply_symm_apply _).symm,
        (Functor.map_id_apply R _ _).symm⟩))
    · rw [hφ₂, yonedaEquiv_comp]
      refine (congrArg ((edgewiseSubdivision.map r).app _)
        ((yonedaEquiv (X := edgewiseSubdivision.obj R)).apply_symm_apply _)).trans ?_
      exact ((yonedaEquiv_comp G r).symm.trans (congrArg yonedaEquiv hG')).trans
        (yonedaEquiv.apply_symm_apply τ)

end SSet.TwistedArrow
