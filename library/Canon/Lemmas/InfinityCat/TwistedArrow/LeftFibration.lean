import Canon.AlgebraicTopology.Quasicategory.ObjectClassifier
import Canon.Lemmas.InfinityCat.SubcomplexGlue
import Canon.Lemmas.InfinityCat.TwistedArrow.Box

/-!
# The twisted arrows of a quasicategory form a left fibration

For a quasicategory `X` the map from the edgewise subdivision to `Xᵒᵖ × X` is a left fibration.
A lifting problem against `Λ[n + 1, k]` is an extension problem along the box of the horn in
`Δ[2n + 3]`, and that inclusion is inner anodyne, by toggling one of the two copies of `k`.

See more: Lurie, *Higher algebra*, Proposition 5.2.1.3.

## Main results

* `SSet.TwistedArrow.isLeftFibration_twistedDiagonal`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet.TwistedArrow

open SimplexCategory

variable {n : ℕ} (k : Fin (n + 2))

/-- The missing vertex sets: they meet both halves and a copy of each vertex other than `k`. -/
def Missing (s : Finset (Fin ((edgewise.obj ⦋n + 1⦌).len + 1))) : Prop :=
  (∃ a, leftCopy (m := ⦋n + 1⦌) a ∈ s) ∧ (∃ a, rightCopy (m := ⦋n + 1⦌) a ∈ s) ∧
    ∀ a, a ≠ k → leftCopy (m := ⦋n + 1⦌) a ∈ s ∨ rightCopy (m := ⦋n + 1⦌) a ∈ s

open scoped Classical in
/-- The toggled copy of `k`. -/
noncomputable def pivot (s : Finset (Fin ((edgewise.obj ⦋n + 1⦌).len + 1))) :
    Fin ((edgewise.obj ⦋n + 1⦌).len + 1) :=
  if ∃ a, k < a ∧ leftCopy (m := ⦋n + 1⦌) a ∈ s then leftCopy (m := ⦋n + 1⦌) k
  else rightCopy (m := ⦋n + 1⦌) k

/-- Lying over the horn means avoiding both copies of a vertex other than `k`. -/
lemma mem_box_horn_iff {left : Prop} {d : SimplexCategoryᵒᵖ}
    (y : (Δ[(edgewise.obj ⦋n + 1⦌).len] : SSet.{u}).obj d) :
    y ∈ (box (Λ[n + 1, k] : (Δ[n + 1] : SSet.{u}).Subcomplex) left).obj d ↔
      (left ∧ ∀ i, ∃ a, leftCopy (m := ⦋n + 1⦌) a = stdSimplex.asOrderHom y i) ∨
      (∀ i, ∃ a, rightCopy (m := ⦋n + 1⦌) a = stdSimplex.asOrderHom y i) ∨
      ∃ a, a ≠ k ∧ ∀ i, stdSimplex.asOrderHom y i ≠ leftCopy (m := ⦋n + 1⦌) a ∧
        stdSimplex.asOrderHom y i ≠ rightCopy (m := ⦋n + 1⦌) a := by
  refine or_congr Iff.rfl (or_congr Iff.rfl ⟨?_, ?_⟩)
  · rintro ⟨l, f, -, hA, h⟩
    obtain ⟨a, ha, ha'⟩ := (mem_horn_iff_notMem_range (d := l.len) _ _).1 hA
    exact ⟨a, ha, fun i => ⟨fun e => ha' ⟨_, (h i a (Or.inl e.symm)).choose_spec⟩,
      fun e => ha' ⟨_, (h i a (Or.inr e.symm)).choose_spec⟩⟩⟩
  · rintro ⟨a, ha, h⟩
    refine ⟨_, δ a, strictMono_δ a, (objEquiv_symm_δ_mem_horn_iff a k).2 ha, fun i c hc => ?_⟩
    obtain rfl | ⟨e, rfl⟩ := Fin.eq_self_or_eq_succAbove a c
    · exact (hc.elim (fun he => (h i).1 he.symm) fun he => (h i).2 he.symm).elim
    · exact ⟨e, rfl⟩

/-- The toggle data of the box of a horn. -/
noncomputable def toggle (hk : k < Fin.last (n + 1)) :
    Toggle (box (Λ[n + 1, k] : (Δ[n + 1] : SSet.{u}).Subcomplex) True) where
  Missing := Missing k
  pivot := pivot k
  rank s := by
    classical exact if ∃ a, k < a ∧ leftCopy (m := ⦋n + 1⦌) a ∈ s then 1 else 0
  missing_iff {d} x _ := by
    rw [mem_box_horn_iff]
    constructor
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩, h⟩ (⟨-, hL⟩ | hR | ⟨c, hc, hC⟩)
      · obtain ⟨i, hi⟩ := stdSimplex.mem_vertexSet.1 hb
        obtain ⟨a', ha'⟩ := hL i
        exact (leftCopy_lt_rightCopy a' b).ne (ha'.trans hi)
      · obtain ⟨i, hi⟩ := stdSimplex.mem_vertexSet.1 ha
        obtain ⟨b', hb'⟩ := hR i
        exact (leftCopy_lt_rightCopy a b').ne' (hb'.trans hi)
      · rcases h c hc with h' | h' <;> obtain ⟨i, hi⟩ := stdSimplex.mem_vertexSet.1 h'
        · exact (hC i).1 hi
        · exact (hC i).2 hi
    · intro h
      refine ⟨?_, ?_, ?_⟩
      · by_contra h'
        refine h (Or.inr (Or.inl fun i => ?_))
        rcases exists_copy (m := ⦋n + 1⦌) (x i) with ⟨a, ha⟩ | ha
        · exact absurd ⟨a, stdSimplex.mem_vertexSet.2 ⟨i, ha.symm⟩⟩ h'
        · exact ha
      · by_contra h'
        refine h (Or.inl ⟨trivial, fun i => ?_⟩)
        rcases exists_copy (m := ⦋n + 1⦌) (x i) with ha | ⟨a, ha⟩
        · exact ha
        · exact absurd ⟨a, stdSimplex.mem_vertexSet.2 ⟨i, ha.symm⟩⟩ h'
      · intro a ha
        by_contra h'
        rw [not_or] at h'
        exact h (Or.inr (Or.inr ⟨a, ha, fun i =>
          ⟨fun e => h'.1 (stdSimplex.mem_vertexSet.2 ⟨i, e⟩),
            fun e => h'.2 (stdSimplex.mem_vertexSet.2 ⟨i, e⟩)⟩⟩))
  insert_mem {s} hs hp := by
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, h⟩ := hs
    refine ⟨⟨⟨a, Finset.mem_insert_of_mem ha⟩, ⟨b, Finset.mem_insert_of_mem hb⟩,
      fun c hc => (h c hc).imp Finset.mem_insert_of_mem Finset.mem_insert_of_mem⟩, ?_⟩
    by_cases hS : ∃ c, k < c ∧ leftCopy (m := ⦋n + 1⦌) c ∈ s
    · obtain ⟨c, hc, hc'⟩ := hS
      rw [pivot, pivot, if_pos ⟨c, hc, Finset.mem_insert_of_mem hc'⟩, if_pos ⟨c, hc, hc'⟩]
    · have e : pivot k s = rightCopy (m := ⦋n + 1⦌) k := if_neg hS
      rw [e, pivot, if_neg]
      rintro ⟨c, hc, hc'⟩
      rcases Finset.mem_insert.1 hc' with h' | h'
      · exact (leftCopy_lt_rightCopy c k).ne h'
      · exact hS ⟨c, hc, h'⟩
  erase_mem {s} hs hp := by
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, h⟩ := hs
    have hlast : k < Fin.last (n + 1) := hk
    by_cases hS : ∃ c, k < c ∧ leftCopy (m := ⦋n + 1⦌) c ∈ s
    · obtain ⟨c, hc, hc'⟩ := hS
      have e : pivot k s = leftCopy (m := ⦋n + 1⦌) k := if_pos ⟨c, hc, hc'⟩
      have hne : leftCopy (m := ⦋n + 1⦌) c ≠ leftCopy (m := ⦋n + 1⦌) k :=
        fun h' => hc.ne' (leftCopy_injective h')
      rw [e]
      refine ⟨⟨⟨c, Finset.mem_erase.2 ⟨hne, hc'⟩⟩,
        ⟨b, Finset.mem_erase.2 ⟨(leftCopy_lt_rightCopy k b).ne', hb⟩⟩, fun j hj => ?_⟩,
        if_pos ⟨c, hc, Finset.mem_erase.2 ⟨hne, hc'⟩⟩⟩
      exact (h j hj).imp (fun h' => Finset.mem_erase.2 ⟨fun h'' => hj (leftCopy_injective h''), h'⟩)
        (fun h' => Finset.mem_erase.2 ⟨(leftCopy_lt_rightCopy k j).ne', h'⟩)
    · have e : pivot k s = rightCopy (m := ⦋n + 1⦌) k := if_neg hS
      rw [e]
      refine ⟨⟨⟨a, Finset.mem_erase.2 ⟨(leftCopy_lt_rightCopy a k).ne, ha⟩⟩,
        ⟨Fin.last (n + 1), Finset.mem_erase.2 ⟨fun h' => hlast.ne' (rightCopy_injective h'),
          (h _ hlast.ne').resolve_left fun h' => hS ⟨_, hlast, h'⟩⟩⟩, fun j hj => ?_⟩,
        if_neg fun ⟨c, hc, hc'⟩ => hS ⟨c, hc, Finset.mem_of_mem_erase hc'⟩⟩
      exact (h j hj).imp (fun h' => Finset.mem_erase.2 ⟨(leftCopy_lt_rightCopy j k).ne, h'⟩)
        (fun h' => Finset.mem_erase.2 ⟨fun h'' => hj (rightCopy_injective h''), h'⟩)
  exists_lt {s} hs := by
    obtain ⟨⟨a, ha⟩, -, -⟩ := hs
    by_cases hS : ∃ c, k < c ∧ leftCopy (m := ⦋n + 1⦌) c ∈ s
    · obtain ⟨c, hc, hc'⟩ := hS
      exact ⟨_, hc', by rw [pivot, if_pos ⟨c, hc, hc'⟩]; exact leftCopy_lt_leftCopy.2 hc⟩
    · exact ⟨_, ha, by rw [pivot, if_neg hS]; exact leftCopy_lt_rightCopy _ _⟩
  rank_lt {s t} _ _ hps hpt hne hc hsub := by
    classical
    have hts : pivot k t ∈ s := by
      by_contra h
      refine hne (Finset.eq_of_subset_of_card_le (fun j hj => ?_) hc.symm.le)
      exact (Finset.mem_insert.1 (hsub hj)).resolve_left fun e => h (e ▸ hj)
    by_cases hT : ∃ c, k < c ∧ leftCopy (m := ⦋n + 1⦌) c ∈ t
    · by_cases hS : ∃ c, k < c ∧ leftCopy (m := ⦋n + 1⦌) c ∈ s
      · rw [pivot, if_pos hT] at hts
        rw [pivot, if_pos hS] at hps
        exact absurd hts hps
      · rw [if_neg hS, if_pos hT]
        exact Nat.zero_lt_one
    · have hS : ¬ ∃ c, k < c ∧ leftCopy (m := ⦋n + 1⦌) c ∈ s := by
        rintro ⟨c, hc, hc'⟩
        rcases Finset.mem_insert.1 (hsub hc') with h | h
        · rw [pivot, if_neg hT] at h
          exact (leftCopy_lt_rightCopy c k).ne h
        · exact hT ⟨c, hc, h⟩
      rw [pivot, if_neg hT] at hts
      rw [pivot, if_neg hS] at hps
      exact absurd hts hps

/-- The pivot is never the last vertex. -/
lemma exists_gt_pivot (hk : k < Fin.last (n + 1))
    {s : Finset (Fin ((edgewise.obj ⦋n + 1⦌).len + 1))} (hs : Missing k s) :
    ∃ j ∈ s, pivot k s < j := by
  obtain ⟨-, ⟨b, hb⟩, h⟩ := hs
  by_cases hS : ∃ c, k < c ∧ leftCopy (m := ⦋n + 1⦌) c ∈ s
  · exact ⟨_, hb, by rw [pivot, if_pos hS]; exact leftCopy_lt_rightCopy _ _⟩
  · exact ⟨_, (h _ hk.ne').resolve_left fun h' => hS ⟨_, hk, h'⟩,
      by rw [pivot, if_neg hS]; exact rightCopy_lt_rightCopy.2 hk⟩

/-- The twisted arrows of a quasicategory form a left fibration over `Xᵒᵖ × X`. -/
theorem isLeftFibration_twistedDiagonal (X : SSet.{u}) [Quasicategory X] :
    IsLeftFibration X.twistedDiagonal := by
  intro n k hk
  refine ⟨fun {a b} sq => ?_⟩
  let bL : X.obj (op ⦋n + 1⦌) := opObjEquiv (yonedaEquiv b).1
  let bR : X.obj (op ⦋n + 1⦌) := (yonedaEquiv b).2
  have hface : ∀ (l : SimplexCategory) (f : l ⟶ ⦋n + 1⦌)
      (hA : stdSimplex.objEquiv.symm f ∈ (Λ[n + 1, k] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj _),
      X.twistedDiagonal.app _ (a.app (op l) ⟨_, hA⟩) =
        (X.op ⊗ X).map f.op (yonedaEquiv b) := fun l f hA =>
    ((congrArg (fun φ : (Λ[n + 1, k] : SSet.{u}) ⟶ X.op ⊗ X => φ.app (op l) ⟨_, hA⟩) sq.w).trans
      (congrArg (fun w => b.app (op l) (stdSimplex.objEquiv.symm w))
        (Category.comp_id f).symm)).trans
      (NatTrans.naturality_apply b f.op (stdSimplex.objEquiv.symm (𝟙 _)))
  obtain ⟨F, hF⟩ := exists_boxMap (X := X) (a := a) (bL := bL) (bR := bR) (left := True)
    (fun _ l f hA => congrArg Prod.fst (hface l f hA))
    (fun l f hA => congrArg Prod.snd (hface l f hA))
  obtain ⟨G, hG⟩ := InfinityCat.exists_inner_extension
    ((toggle.{u} k hk).innerAnodyneExtensions (exists_gt_pivot k hk)) F
  let σ : X.obj (op (edgewise.obj ⦋n + 1⦌)) := yonedaEquiv G
  refine ⟨⟨{ l := (yonedaEquiv (X := edgewiseSubdivision.obj X)).symm σ,
             fac_left := ?_, fac_right := ?_ }⟩⟩
  · refine horn.hom_ext _ _ fun j hj => ?_
    change X.map (edgewise.map (δ j)).op σ = _
    refine (map_eq_of_extension hG (edgewise.map (δ j)) (Or.inr (Or.inr ⟨_, δ j, strictMono_δ j,
      (objEquiv_symm_δ_mem_horn_iff j k).2 hj,
      fun i c hc => exists_of_comp_edgewise_map (δ j) (𝟙 _) i hc⟩))).trans ?_
    exact hF _ _ _ (Or.inl ⟨_, δ j, strictMono_δ j, (objEquiv_symm_δ_mem_horn_iff j k).2 hj, 𝟙 _,
      (Category.id_comp _).trans ((stdSimplex.objEquiv.{u}).apply_symm_apply _).symm,
      (Functor.map_id_apply X _ _).symm⟩)
  · apply yonedaEquiv.injective
    rw [yonedaEquiv_comp]
    refine (congrArg (X.twistedDiagonal.app _)
      ((yonedaEquiv (X := edgewiseSubdivision.obj X)).apply_symm_apply _)).trans ?_
    refine Prod.ext ?_ ?_
    · change X.map (AugmentedSimplexCategory.inl' ⦋n + 1⦌ ⦋n + 1⦌).op σ = bL
      refine (map_eq_of_extension hG _
        (Or.inl ⟨trivial, fun i => ⟨Fin.rev i, congrArg _ (Fin.rev_rev i)⟩⟩)).trans ?_
      exact hF _ _ _ (Or.inr (Or.inl ⟨trivial, 𝟙 _,
        (Category.id_comp _).trans ((stdSimplex.objEquiv.{u}).apply_symm_apply _).symm,
        (Functor.map_id_apply X _ _).symm⟩))
    · change X.map (AugmentedSimplexCategory.inr' ⦋n + 1⦌ ⦋n + 1⦌).op σ = bR
      refine (map_eq_of_extension hG _ (Or.inr (Or.inl fun i => ⟨i, rfl⟩))).trans ?_
      exact hF _ _ _ (Or.inr (Or.inr ⟨𝟙 _,
        (Category.id_comp _).trans ((stdSimplex.objEquiv.{u}).apply_symm_apply _).symm,
        (Functor.map_id_apply X _ _).symm⟩))

end SSet.TwistedArrow
