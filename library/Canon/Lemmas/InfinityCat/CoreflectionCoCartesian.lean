import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.InfinityCat.Boundary
import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.CoreflectionFibre

/-!
# Coreflections of coCartesian edges

Let `p` be a coCartesian fibration over a quasicategory whose coCartesian edges preserve `P`.
A square in the fibres over an edge of the base, from an edge of `P` to a coCartesian edge, with
coreflections at its two ends, has a coCartesian edge of `P` as soon as the transport of the
first coreflection is a coreflection.  This is why truncations of coCartesian sections of a family
with t-exact transition functors are coCartesian sections.

## Main results

* `InfinityCat.IsStronglyFinal.isInvertibleEdge`: edges between strongly final vertices.
* `InfinityCat.IsCoCartesianFibration.isCoCartesianEdge_coreflection`: the criterion.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X S : SSet.{u}}

/-- Three edges forming a triangle bound a `2`-simplex when its last vertex is strongly final. -/
theorem IsStronglyFinal.nonempty_compStruct {x₀ x₁ x₂ : X _⦋0⦌} (hx : IsStronglyFinal x₂)
    (e₀₁ : Edge x₀ x₁) (e₁₂ : Edge x₁ x₂) (e₀₂ : Edge x₀ x₂) :
    Nonempty (Edge.CompStruct e₀₁ e₁₂ e₀₂) := by
  obtain ⟨σ, hσ⟩ := boundary.exists_desc (X := X) (n := 0)
    ![SSet.yonedaEquiv.symm e₁₂.edge, SSet.yonedaEquiv.symm e₀₂.edge,
      SSet.yonedaEquiv.symm e₀₁.edge] (by
    intro j k hjk
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_δ_comp, yonedaEquiv_δ_comp]
    fin_cases j <;> fin_cases k <;> first | exact absurd hjk (by decide) | simp)
  have h₀ : SSet.yonedaEquiv (boundary.ι 0 ≫ σ) = e₁₂.edge := by
    rw [hσ]; exact Equiv.apply_symm_apply _ _
  have h₁ : SSet.yonedaEquiv (boundary.ι 1 ≫ σ) = e₀₂.edge := by
    rw [hσ]; exact Equiv.apply_symm_apply _ _
  have h₂ : SSet.yonedaEquiv (boundary.ι 2 ≫ σ) = e₀₁.edge := by
    rw [hσ]; exact Equiv.apply_symm_apply _ _
  obtain ⟨τ, hτ⟩ := hx 1 σ (by
    have h := boundary_two_tgt σ 1
    rw [h₁, e₀₂.tgt_eq] at h
    exact h.symm)
  have h := (boundary_ι_comp_eq_iff σ τ).1 hτ
  exact ⟨Edge.CompStruct.mk (SSet.yonedaEquiv τ) ((h 2).trans h₂) ((h 0).trans h₀)
    ((h 1).trans h₁)⟩

/-- An edge between strongly final vertices is invertible. -/
theorem IsStronglyFinal.isInvertibleEdge {x y : X _⦋0⦌} (hx : IsStronglyFinal x)
    (hy : IsStronglyFinal y) (e : Edge x y) : IsInvertibleEdge e := by
  obtain ⟨g⟩ := hx.nonempty_edge y
  exact ⟨g, g, hx.nonempty_compStruct e g (Edge.id x), hy.nonempty_compStruct g e (Edge.id y)⟩

/-- The component of a square at an end, as an arrow. -/
noncomputable abbrev squareSide (Φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X) (i : Fin 2) : Δ[1] ⟶ X :=
  lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 Δ[1]) ≫ Φ

/-- The edge of a square in the first direction at an end of the second. -/
noncomputable abbrev squareTop (Φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X) (r : Fin 2) : Δ[1] ⟶ X :=
  lift (𝟙 Δ[1]) (SSet.const (stdSimplex.obj₀Equiv.symm r)) ≫ Φ

variable {p : X ⟶ S} {P : Set (X _⦋0⦌)}

/-- The side of a square at an end is the value there of the square. -/
theorem squareSide_app (Ψ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X) (i : Fin 2) (d : SimplexCategoryᵒᵖ)
    (r : (Δ[1] : SSet.{u}).obj d) :
    (squareSide Ψ i).app d r = Ψ.app d (endSimplex d i, r) :=
  congrArg (fun z => Ψ.app d (z, r)) (stdSimplex.ext _ _ fun _ => rfl)

/-- The edge of a square at an end is the value there of the square. -/
theorem squareTop_app (Ψ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X) (i : Fin 2) (d : SimplexCategoryᵒᵖ)
    (t : (Δ[1] : SSet.{u}).obj d) :
    (squareTop Ψ i).app d t = Ψ.app d (t, endSimplex d i) :=
  congrArg (fun z => Ψ.app d (t, z)) (stdSimplex.ext _ _ fun _ => rfl)

/-- A square with a constant second end and coreflections as sides has an invertible first end:
coreflections of one vertex are unique up to equivalence. -/
theorem IsCoCartesianFibration.isInvertibleEdge_coreflection_start [Quasicategory X]
    [Quasicategory S] (hp : IsCoCartesianFibration p)
    (hP : ∀ e : X _⦋1⦌, IsCoCartesianEdge p e → X.δ 1 e ∈ P → X.δ 0 e ∈ P)
    (G : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X) {x : X _⦋0⦌} (hG : ι₁ ≫ G = SSet.const x)
    (hside : ∀ i, IsFibreCoreflection p P (squareSide G i)) :
    IsInvertibleEdge (Edge.mk' (SSet.yonedaEquiv (ι₀ ≫ G))) := by
  let g : (Δ[1] : SSet.{u}) ⟶ (fullSubcomplex X P : SSet.{u}) :=
    Subcomplex.lift (ι₀ ≫ G) (range_le_fullSubcomplex _ fun t => by
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
      refine (congrArg (· ∈ P) ?_).mpr (hside i).start_mem
      refine Eq.trans ?_ (squareSide_app G i (op ⦋0⦌) _).symm
      exact congrArg (fun z => G.app (op ⦋0⦌) (z, endSimplex (op ⦋0⦌) 0))
        (stdSimplex.ext _ _ fun l => by fin_cases l; rfl))
  let w := overObjects.mk g G (Subcomplex.lift_ι _ _).symm hG
  have hw : ∀ t : (Δ[1] : SSet.{u}) _⦋0⦌, IsStronglyFinal (w.app _ t) := fun t => by
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    refine hp.isStronglyFinal_of_isFibreCoreflection hP _ ?_
    have h : SSet.yonedaEquiv.symm (w.app _ (stdSimplex.obj₀Equiv.symm i)) =
        SSet.yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm i) ≫ w := SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply])
    rw [h, overObjects.homotopy_comp, overObjects.homotopy_mk]
    refine (congrArg (IsFibreCoreflection p P) ?_).mpr (hside i)
    ext d r
    exact congrArg (fun z => G.app d (z, r)) (stdSimplex.ext _ _ fun l => rfl)
  have := ((hw _).isInvertibleEdge (hw _) (edgeOfHom w)).map
    (overObjects.base _ _ ≫ (fullSubcomplex X P).ι)
  refine isInvertibleEdge_of_edge_eq ?_ this
  change (overObjects.base _ _ ≫ (fullSubcomplex X P).ι).app _ (SSet.yonedaEquiv w) = _
  rw [← SSet.yonedaEquiv_comp, ← Category.assoc, overObjects.mk_base, Subcomplex.lift_ι]
  rfl

/-- Two squares over the same edge with the same first side, the same second end and coreflections
as sides are two faces of a prism, with the second end degenerate on the third. -/
theorem IsCoCartesianFibration.exists_coreflection_prism [Quasicategory X] [Quasicategory S]
    (hp : IsCoCartesianFibration p)
    (hP : ∀ e : X _⦋1⦌, IsCoCartesianEdge p e → X.δ 1 e ∈ P → X.δ 0 e ∈ P)
    (Φ H : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X) (v : Δ[1] ⟶ S) (hΦp : Φ ≫ p = fst _ _ ≫ v)
    (hHp : H ≫ p = fst _ _ ≫ v) (hzero : squareSide Φ 0 = squareSide H 0)
    (hone : squareTop Φ 1 = squareTop H 1)
    (hΦ : IsFibreCoreflection p P (squareSide Φ 1))
    (hH : ∀ i, IsFibreCoreflection p P (squareSide H i)) :
    ∃ F : (Δ[2] : SSet.{u}) ⊗ Δ[1] ⟶ X, (stdSimplex.δ 2 ▷ Δ[1]) ≫ F = Φ ∧
      (stdSimplex.δ 1 ▷ Δ[1]) ≫ F = H ∧
      ι₁ ≫ (stdSimplex.δ 0 ▷ Δ[1]) ≫ F =
        SSet.const ((squareTop H 1).app _ (endSimplex (op ⦋0⦌) 1)) := by
  let horn' : (Δ[2] : SSet.{u}).Subcomplex := stdSimplex.face {0, 1} ⊔ stdSimplex.face {0, 2}
  let B₀₁ : (Δ[2] ⊗ Δ[1] : SSet.{u}).Subcomplex := (stdSimplex.face {0, 1}).preimage (fst _ _)
  let B₀₂ : (Δ[2] ⊗ Δ[1] : SSet.{u}).Subcomplex := (stdSimplex.face {0, 2}).preimage (fst _ _)
  let π : (Δ[2] : SSet.{u}) ⟶ Δ[1] := stdSimplex.σ 1
  have hzero' : ∀ d r, Φ.app d (endSimplex d 0, r) = H.app d (endSimplex d 0, r) := fun d r =>
    ((squareSide_app Φ 0 d r).symm.trans
      (congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ X => φ.app d r) hzero)).trans (squareSide_app H 0 d r)
  have hone' : ∀ d t, Φ.app d (t, endSimplex d 1) = H.app d (t, endSimplex d 1) := fun d t =>
    ((squareTop_app Φ 1 d t).symm.trans
      (congrArg (fun φ : (Δ[1] : SSet.{u}) ⟶ X => φ.app d t) hone)).trans (squareTop_app H 1 d t)
  have hπ : ∀ d (w : (Δ[2] : SSet.{u}).obj d) (i : Fin 3),
      w ∈ (stdSimplex.face {i} : (Δ[2] : SSet.{u}).Subcomplex).obj d →
        π.app d w = endSimplex d (Fin.predAbove 1 i) := by
    rintro ⟨⟨q⟩⟩ w i hw
    refine stdSimplex.ext _ _ fun l => ?_
    exact congrArg (Fin.predAbove 1) (Finset.mem_singleton.1 ((stdSimplex.mem_face_iff _ w).1 hw l))
  obtain ⟨G, hG₁, hG₂⟩ := exists_glue B₀₁ B₀₂ (B₀₁ ⊔ B₀₂) le_rfl
    (B₀₁.ι ≫ π ▷ Δ[1] ≫ Φ) (B₀₂.ι ≫ π ▷ Δ[1] ≫ H) (by
      rintro d ⟨w, r⟩ h h'
      have hw : w ∈ (stdSimplex.face {0} : (Δ[2] : SSet.{u}).Subcomplex).obj d := by
        obtain ⟨⟨q⟩⟩ := d
        refine (stdSimplex.mem_face_iff _ w).2 fun l => ?_
        exact (by decide : ∀ i : Fin 3, i ∈ ({0, 1} : Finset (Fin 3)) →
          i ∈ ({0, 2} : Finset (Fin 3)) → i ∈ ({0} : Finset (Fin 3))) _
          ((stdSimplex.mem_face_iff _ w).1 h l) ((stdSimplex.mem_face_iff _ w).1 h' l)
      exact ((congrArg (fun z => Φ.app d (z, r)) (hπ d w 0 hw)).trans (hzero' d r)).trans
        (congrArg (fun z => H.app d (z, r)) (hπ d w 0 hw)).symm)
  let h : (horn' : SSet.{u}) ⊗ Δ[1] ⟶ X := Subcomplex.lift (horn'.ι ▷ Δ[1]) (by
    rintro k _ ⟨⟨⟨w, hw⟩, r⟩, rfl⟩
    exact hw) ≫ G
  have hh₁ : ∀ d w r (hw : w ∈ (stdSimplex.face {0, 1} : (Δ[2] : SSet.{u}).Subcomplex).obj d),
      h.app d (⟨w, Or.inl hw⟩, r) = Φ.app d (π.app d w, r) :=
    fun d w r hw => hG₁ d (w, r) (Or.inl hw) hw
  have hh₂ : ∀ d w r (hw : w ∈ (stdSimplex.face {0, 2} : (Δ[2] : SSet.{u}).Subcomplex).obj d),
      h.app d (⟨w, Or.inr hw⟩, r) = H.app d (π.app d w, r) :=
    fun d w r hw => hG₂ d (w, r) (Or.inr hw) hw
  have hface : ∀ (i j : Fin 3), j ≠ i → ∀ d (t : (Δ[1] : SSet.{u}).obj d),
      (stdSimplex.δ (n := 1) i).app d t ∈
        (stdSimplex.face (Finset.univ.erase i) : (Δ[2] : SSet.{u}).Subcomplex).obj d := by
    rintro i - - ⟨⟨q⟩⟩ t
    exact (stdSimplex.mem_face_iff _ _).2 fun l =>
      Finset.mem_erase.2 ⟨Fin.succAbove_ne _ _, Finset.mem_univ _⟩
  have hmem : ∀ b : (Δ[2] : SSet.{u}) _⦋0⦌, b ∈ horn'.obj (op ⦋0⦌) := fun b => by
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective b
    rcases (by decide : ∀ i : Fin 3, i ∈ ({0, 1} : Finset (Fin 3)) ∨
      i ∈ ({0, 2} : Finset (Fin 3))) i with hi | hi
    · exact Or.inl ((stdSimplex.mem_face_iff _ _).2 fun _ => hi)
    · exact Or.inr ((stdSimplex.mem_face_iff _ _).2 fun _ => hi)
  obtain ⟨F, hF, hF₁, -, -⟩ := hp.exists_coreflection_extension hP horn' hmem
    (π ≫ squareTop H 1) h
    (by
      ext d ⟨⟨w, hw⟩, r⟩
      have hb : ∀ t r', p.app d (H.app d (t, r')) = v.app d t := fun t r' =>
        congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ S => φ.app d (t, r')) hHp
      have hb' : ∀ t r', p.app d (Φ.app d (t, r')) = v.app d t := fun t r' =>
        congrArg (fun φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ S => φ.app d (t, r')) hΦp
      refine Eq.trans ?_ (hb _ _).symm
      rcases hw with hw | hw
      · exact (congrArg (p.app d) (hh₁ d w r hw)).trans (hb' _ _)
      · exact (congrArg (p.app d) (hh₂ d w r hw)).trans (hb _ _))
    (by
      ext d ⟨w, hw⟩
      have hc : H.app d (π.app d w, endSimplex d 1) = (π ≫ squareTop H 1).app d w :=
        congrArg (fun z => H.app d (π.app d w, z)) (stdSimplex.ext _ _ fun _ => rfl)
      refine Eq.trans ?_ hc
      rcases hw with hw | hw
      · exact (hh₁ d w _ hw).trans (hone' d _)
      · exact hh₂ d w _ hw)
    (fun a => by
      obtain ⟨w, hw⟩ := a
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective w
      have hi : π.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) =
          endSimplex (op ⦋0⦌) (Fin.predAbove 1 i) := stdSimplex.ext _ _ fun l => by
        fin_cases l; rfl
      have hstart : ∀ Ψ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X,
          IsFibreCoreflection p P (squareSide Ψ (Fin.predAbove 1 i)) →
          Ψ.app (op ⦋0⦌) (π.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i),
            endSimplex (op ⦋0⦌) 0) ∈ P := fun Ψ hΨ =>
        (congrArg (· ∈ P) ((congrArg (fun z => Ψ.app (op ⦋0⦌) (z, endSimplex (op ⦋0⦌) 0)) hi).trans
          (squareSide_app Ψ _ _ _).symm)).mpr hΨ.start_mem
      rcases hw with hw | hw
      · refine (congrArg (· ∈ P) (hh₁ _ _ _ hw)).mpr (hstart Φ ?_)
        rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) (Fin.predAbove 1 i) with hj | hj <;> rw [hj]
        · rw [hzero]
          exact hH 0
        · exact hΦ
      · exact (congrArg (· ∈ P) (hh₂ _ _ _ hw)).mpr (hstart H (hH _)))
    fun n b _ hb => by
      have hb2 : stdSimplex.asOrderHom b (Fin.last (n + 1)) = 2 := by
        by_contra hne
        refine hb (Or.inl ((stdSimplex.mem_face_iff _ b).2 fun l => ?_))
        exact (by decide : ∀ i j : Fin 3, i ≤ j → ¬ j = 2 → i ∈ ({0, 1} : Finset (Fin 3))) _ _
          ((stdSimplex.asOrderHom b).monotone (Fin.le_last l)) hne
      refine (congrArg (IsFibreCoreflection p P) ?_).mpr (hH 1)
      ext d r
      have hw₂ : ((Δ[2] : SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
          ((Δ[2] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ (Fin.last (n + 1))).op b)) ∈
          (stdSimplex.face {2} : (Δ[2] : SSet.{u}).Subcomplex).obj d := by
        obtain ⟨⟨q⟩⟩ := d
        exact (stdSimplex.mem_face_iff _ _).2 fun l => Finset.mem_singleton.2 hb2
      have hw₀₂ := hw₂
      refine (hh₂ d _ r ?_).trans ?_
      · obtain ⟨⟨q⟩⟩ := d
        exact (stdSimplex.mem_face_iff _ _).2 fun l => Finset.mem_insert_of_mem
          ((stdSimplex.mem_face_iff _ _).1 hw₂ l)
      · exact (congrArg (fun z => H.app d (z, r)) (hπ d _ 2 hw₀₂)).trans
          (squareSide_app H 1 d r).symm
  have hFh : ∀ d w r (hw : w ∈ horn'.obj d), F.app d (w, r) = h.app d (⟨w, hw⟩, r) :=
    fun d w r hw => congrArg (fun φ : (horn' : SSet.{u}) ⊗ Δ[1] ⟶ X => φ.app d (⟨w, hw⟩, r)) hF
  have hπδ : ∀ (i : Fin 3) d (t : (Δ[1] : SSet.{u}).obj d),
      (∀ l : Fin 2, Fin.predAbove 1 (i.succAbove l) = l) →
        π.app d ((stdSimplex.δ i).app d t) = t := fun i d t hl =>
    stdSimplex.ext _ _ fun l => hl _
  refine ⟨F, ?_, ?_, ?_⟩
  · ext d ⟨t, r⟩
    have hm : (stdSimplex.δ (n := 1) 2).app d t ∈
        (stdSimplex.face {0, 1} : (Δ[2] : SSet.{u}).Subcomplex).obj d := by
      rw [show ({0, 1} : Finset (Fin 3)) = Finset.univ.erase 2 from by decide]
      exact hface 2 0 (by decide) d t
    exact ((hFh d _ r (Or.inl hm)).trans (hh₁ d _ r hm)).trans
      (congrArg (fun z => Φ.app d (z, r)) (hπδ 2 d t (by decide)))
  · ext d ⟨t, r⟩
    have hm : (stdSimplex.δ (n := 1) 1).app d t ∈
        (stdSimplex.face {0, 2} : (Δ[2] : SSet.{u}).Subcomplex).obj d := by
      rw [show ({0, 2} : Finset (Fin 3)) = Finset.univ.erase 1 from by decide]
      exact hface 1 0 (by decide) d t
    exact ((hFh d _ r (Or.inr hm)).trans (hh₂ d _ r hm)).trans
      (congrArg (fun z => H.app d (z, r)) (hπδ 1 d t (by decide)))
  · rw [ι₁_comp_assoc, hF₁]
    ext d t
    refine (congrArg ((squareTop H 1).app d) (stdSimplex.ext _ _ fun l => ?_)).trans
      (NatTrans.naturality_apply (squareTop H 1) _ _)
    exact (by decide : ∀ b : Fin 2, Fin.predAbove 1 ((0 : Fin 3).succAbove b) = 1)
      (stdSimplex.asOrderHom t l)

/-- **The coreflection of a coCartesian edge is coCartesian** when the transport of the
coreflection at its source is a coreflection. -/
theorem IsCoCartesianFibration.isCoCartesianEdge_coreflection [Quasicategory X] [Quasicategory S]
    (hp : IsCoCartesianFibration p)
    (hP : ∀ e : X _⦋1⦌, IsCoCartesianEdge p e → X.δ 1 e ∈ P → X.δ 0 e ∈ P)
    (H : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X) (v : Δ[1] ⟶ S) (hHp : H ≫ p = fst _ _ ≫ v)
    (hH : ∀ i, IsFibreCoreflection p P (squareSide H i))
    (hbot : IsCoCartesianEdge p (SSet.yonedaEquiv (squareTop H 1)))
    (htr : ∀ Φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X, Φ ≫ p = fst _ _ ≫ v →
      IsCoCartesianEdge p (SSet.yonedaEquiv (squareTop Φ 0)) →
      IsCoCartesianEdge p (SSet.yonedaEquiv (squareTop Φ 1)) →
      squareSide Φ 0 = squareSide H 0 → IsFibreCoreflection p P (squareSide Φ 1)) :
    IsCoCartesianEdge p (SSet.yonedaEquiv (squareTop H 0)) := by
  have := hp.1
  let fixedPart : (Δ[1] : SSet.{u}).Subcomplex := stdSimplex.face {1}
  obtain ⟨Φ, hΦp, hΦfix, hΦ₀, hΦe⟩ := hp.exists_transport_of_mono fixedPart.ι (squareSide H 0)
    (fst _ _ ≫ v) ((Δ[1] ◁ fixedPart.ι) ≫ H)
    (by
      rw [Category.assoc, hHp])
    (by rw [Category.assoc, hHp])
    (by
      ext d k
      rfl)
    (fun k => by
      rw [lift_whiskerLeft_assoc, const_comp]
      convert hbot using 2
      refine congrArg (fun z => lift (𝟙 Δ[1]) (SSet.const z) ≫ H) ?_
      exact stdSimplex.ext _ _ fun l =>
        Finset.mem_singleton.1 ((stdSimplex.mem_face_iff _ k.1).1 k.2 l))
  have hend : ∀ d, endSimplex.{u} d 1 ∈ fixedPart.obj d := by
    rintro ⟨⟨q⟩⟩
    exact (stdSimplex.mem_face_iff _ _).2 fun _ => Finset.mem_singleton.2 rfl
  have hfix : ∀ d t, Φ.app d (t, endSimplex d 1) = H.app d (t, endSimplex d 1) := fun d t =>
    congrArg (fun φ : Δ[1] ⊗ (fixedPart : SSet.{u}) ⟶ X => φ.app d (t, ⟨_, hend d⟩)) hΦfix
  have hone : squareTop Φ 1 = squareTop H 1 := by
    ext d t
    exact ((squareTop_app Φ 1 d t).trans (hfix d t)).trans (squareTop_app H 1 d t).symm
  have hΦ₁ : IsFibreCoreflection p P (squareSide Φ 1) := htr Φ hΦp (hΦe _) (hΦe _) hΦ₀
  obtain ⟨F, hF₂, hF₁, hF₀⟩ :=
    hp.exists_coreflection_prism hP Φ H v hΦp hHp hΦ₀ hone hΦ₁ hH
  let d₀ := (stdSimplex.δ 0 ▷ Δ[1]) ≫ F
  have hd₀ : ∀ i, IsFibreCoreflection p P (squareSide d₀ i) := by
    intro i
    rcases (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i with rfl | rfl
    · refine (congrArg (IsFibreCoreflection p P) ?_).mpr hΦ₁
      rw [← hF₂]
      simp only [d₀, squareSide, lift_whiskerRight_assoc, const_comp]
      exact congrArg (fun z => lift (SSet.const z) (𝟙 Δ[1]) ≫ F) (stdSimplex.ext _ _ fun _ => rfl)
    · refine (congrArg (IsFibreCoreflection p P) ?_).mpr (hH 1)
      rw [← hF₁]
      simp only [d₀, squareSide, lift_whiskerRight_assoc, const_comp]
      exact congrArg (fun z => lift (SSet.const z) (𝟙 Δ[1]) ≫ F) (stdSimplex.ext _ _ fun _ => rfl)
  have hinv := hp.isInvertibleEdge_coreflection_start hP d₀ hF₀ hd₀
  have htop : ∀ (G : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X), ι₀ ≫ G = squareTop G 0 := fun G => by
    ext d t
    exact congrArg (fun z => G.app d (t, z)) (stdSimplex.ext _ _ fun _ => rfl)
  have hδ : ∀ i, X.δ i (SSet.yonedaEquiv (ι₀ ≫ F)) =
      SSet.yonedaEquiv (squareTop ((stdSimplex.δ i ▷ Δ[1]) ≫ F) 0) := fun i => by
    rw [← htop, ι₀_comp_assoc]
    exact (yonedaEquiv_δ_comp i _).symm
  refine (congrArg (IsCoCartesianEdge p) ((hδ 1).trans (by rw [hF₁]))).mp
    (IsCoCartesianEdge.long_of_triangle hp.1 (SSet.yonedaEquiv (ι₀ ≫ F)) ?_ ?_)
  · rw [hδ, hF₂]
    exact hΦe _
  · rw [hδ, ← htop]
    exact isCoCartesianEdge_of_invStruct p hinv.nonempty_invStruct

end InfinityCat
