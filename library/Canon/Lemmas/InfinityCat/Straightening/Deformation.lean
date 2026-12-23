import Canon.Lemmas.InfinityCat.FibrewiseTrivialFibration
import Canon.Lemmas.InfinityCat.Straightening.FibrewiseBijective
import Canon.Lemmas.InfinityCat.Straightening.Homotopy

/-!
# Extension of maps along a deformation of the base

Let `π : E ⟶ B` be a coCartesian fibration and `K` a homotopy of `B` from the identity, constant
over a map `b : B ⟶ S`, keeping a simplicial subset `B'` and ending in it.  The lift of `K` with
coCartesian components retracts `E` to the part over `B'` up to a homotopy that becomes vertical
after a map into a coCartesian fibration over `S`, so maps over `S` that preserve coCartesian
edges extend from the part over `B'`, with parameters and relative to a subobject of them.  For
`S × A`, `A` a part of a simplex stable under its contraction to the last vertex, they extend from
every stable part with the last vertex.

## Main results

* `InfinityCat.Straightening.exists_lift_deformation`
* `InfinityCat.Straightening.exists_marked_extension_of_deformation`
* `InfinityCat.Straightening.exists_marked_extension_last`
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat.Straightening

variable {E B S Y Z : SSet.{u}} {π : E ⟶ B} {q : Y ⟶ S}

/-- A homotopy of the base from the identity lifts to one of the total space with coCartesian
components, whose end preserves coCartesian edges. -/
theorem exists_lift_deformation (hπ : IsCoCartesianFibration π) (K : B ⊗ Δ[1] ⟶ B)
    (hK₀ : ι₀ ≫ K = 𝟙 B) :
    ∃ H : E ⊗ Δ[1] ⟶ E, H ≫ π = π ▷ Δ[1] ≫ K ∧ ι₀ ≫ H = 𝟙 E ∧
      (∀ k : E _⦋0⦌,
        IsCoCartesianEdge π (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H))) ∧
      ∀ f : E _⦋1⦌, IsCoCartesianEdge π f → IsCoCartesianEdge π ((ι₁ ≫ H).app _ f) := by
  have hbot : ∀ {d : SimplexCategoryᵒᵖ}, IsEmpty (((⊥ : E.Subcomplex) : SSet.{u}).obj d) :=
    fun {d} ↦ ⟨fun x : ((⊥ : E.Subcomplex) : SSet.{u}).obj d ↦ (show False from x.2)⟩
  let g : ((⊥ : E.Subcomplex) : SSet.{u}) ⊗ Δ[1] ⟶ E := fst _ _ ≫ (⊥ : E.Subcomplex).ι
  obtain ⟨H, hH, -, hH₀, hc⟩ := hπ.exists_coCartesian_homotopy_of_mono (⊥ : E.Subcomplex).ι (𝟙 E)
    (π ▷ Δ[1] ≫ K) g
    (by rw [Category.id_comp, ← Category.assoc, ι₀_comp, Category.assoc, hK₀, Category.comp_id])
    (hom_ext_of_forall_isEmpty (fun d ↦ ⟨fun x : (((⊥ : E.Subcomplex) : SSet.{u}) ⊗ Δ[1]).obj d ↦
      (show False from x.1.2)⟩) _ _)
    (hom_ext_of_forall_isEmpty (fun d ↦ hbot) _ _) (fun k ↦ k.2.elim)
  refine ⟨H, hH, hH₀, hc, fun f hf ↦ ?_⟩
  let φ : (Δ[1] : SSet.{u}) ⟶ E := SSet.yonedaEquiv.symm f
  let G : Δ[1] ⊗ Δ[1] ⟶ E := lift (snd _ _ ≫ φ) (fst _ _) ≫ H
  have hend : ∀ ε : Fin 2, timeEnd ε Δ[1] ≫ G =
      φ ≫ lift (𝟙 E) (SSet.const (stdSimplex.obj₀Equiv.symm ε)) ≫ H := fun ε ↦ by
    simp only [G, timeEnd, ← Category.assoc]
    congr 1
  have hι : ∀ ε : Fin 2, lift (𝟙 E) (SSet.const (stdSimplex.obj₀Equiv.symm ε)) =
      if ε = 0 then ι₀ else ι₁ := fun ε ↦ by
    fin_cases ε <;> rfl
  have key := isCoCartesianEdge_timeEnd_one hπ G (fun k ↦ by
    convert hc (φ.app _ k) using 2
    simp only [G, ← Category.assoc]
    congr 1
    ext : 1
    · simp only [Category.assoc, lift_fst, lift_snd_assoc, SSet.const_comp]
    · simp only [Category.assoc, lift_snd, lift_fst]) (by
    rw [hend, hι, if_pos rfl, hH₀, Category.comp_id]
    exact (Equiv.apply_symm_apply _ f).symm ▸ hf)
  rw [hend, hι, if_neg (show (1 : Fin 2) ≠ 0 by decide)] at key
  rwa [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at key

/-- **Extension along a deformation.** A map over `S` on the part over `B'`, with parameters,
and on a subobject of the parameters that preserves coCartesian edges extends to one on the whole
when a deformation of the base over `S` keeps `B'` and ends in it. -/
theorem exists_marked_extension_of_deformation (hπ : IsCoCartesianFibration π)
    (hq : IsCoCartesianFibration q) (b : B ⟶ S) (K : B ⊗ Δ[1] ⟶ B) (hKb : K ≫ b = fst _ _ ≫ b)
    (hK₀ : ι₀ ≫ K = 𝟙 B) (B' : B.Subcomplex)
    (hK' : Subcomplex.range (B'.ι ▷ Δ[1] ≫ K) ≤ B') (hK₁ : Subcomplex.range (ι₁ ≫ K) ≤ B')
    (Z₀ : Z.Subcomplex) (a : ((B'.preimage π).unionProd Z₀ : SSet.{u}) ⟶ Y)
    (ha : a ≫ q = ((B'.preimage π).unionProd Z₀).ι ≫ fst E Z ≫ π ≫ b)
    (ha' : ∀ z : ((B'.preimage π).unionProd Z₀ : SSet.{u}) _⦋1⦌,
      IsCoCartesianEdge π z.1.1 → IsCoCartesianEdge q (a.app _ z)) :
    ∃ F : E ⊗ Z ⟶ Y, F ≫ q = fst E Z ≫ π ≫ b ∧ PreservesCoCartesian π q F ∧
      ((B'.preimage π).unionProd Z₀).ι ≫ F = a := by
  obtain ⟨H, hH, hH₀, hc, hH₁⟩ := exists_lift_deformation hπ K hK₀
  let A := (B'.preimage π).unionProd Z₀
  let G : (E ⊗ Z) ⊗ Δ[1] ⟶ E ⊗ Z := lift (fst E Z ▷ Δ[1] ≫ H) (fst _ _ ≫ snd E Z)
  have hHπ : ∀ {d : SimplexCategoryᵒᵖ} (x : E.obj d) (t : (Δ[1] : SSet.{u}).obj d),
      π.app d (H.app d (x, t)) = K.app d (π.app d x, t) := fun {d} x t ↦
    congrArg (fun φ : E ⊗ Δ[1] ⟶ B ↦ φ.app d (x, t)) hH
  have hGA : Subcomplex.range (A.ι ▷ Δ[1] ≫ G) ≤ A := by
    rintro d _ ⟨⟨⟨⟨x, z⟩, hxz⟩, t⟩, rfl⟩
    obtain h | h := (Subcomplex.mem_unionProd_iff _ _ _).1 hxz
    · exact (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl h)
    · refine (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ?_)
      change π.app d (H.app d (x, t)) ∈ B'.obj d
      rw [hHπ]
      exact hK' d ⟨(⟨_, h⟩, t), rfl⟩
  have hG₁ : Subcomplex.range (ι₁ ≫ G) ≤ A := by
    rintro d _ ⟨⟨x, z⟩, rfl⟩
    refine (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr ?_)
    change π.app d ((ι₁ ≫ H).app d x) ∈ B'.obj d
    refine hK₁ d ⟨π.app d x, ?_⟩
    exact (hHπ x _).symm
  let a₁ : E ⊗ Z ⟶ Y := Subcomplex.lift (ι₁ ≫ G) hG₁ ≫ a
  let g : (A : SSet.{u}) ⊗ Δ[1] ⟶ Y := Subcomplex.lift (A.ι ▷ Δ[1] ≫ G) hGA ≫ a
  have hGb : G ≫ fst E Z ≫ π ≫ b = fst _ _ ≫ fst E Z ≫ π ≫ b := by
    rw [lift_fst_assoc, Category.assoc, reassoc_of% hH, hKb, whiskerRight_fst_assoc,
      whiskerRight_fst_assoc]
  have ha₁ : a₁ ≫ q = fst E Z ≫ π ≫ b := by
    rw [Category.assoc, ha, Subcomplex.lift_ι_assoc, Category.assoc, hGb, ι₁_fst_assoc]
  have hg₁ : ι₁ ≫ g = A.ι ≫ a₁ := by
    simp only [g, a₁, ← Category.assoc]
    congr 1
  have hg : IsVerticalHomotopy q (A.ι ≫ a₁ ≫ q) g := by
    refine ⟨by rw [Category.assoc, ha, Subcomplex.lift_ι_assoc, Category.assoc, hGb,
      whiskerRight_fst_assoc, ha₁], fun k ↦ ?_⟩
    rw [component_eq_app_σ]
    refine ha' _ ?_
    have h := hc k.1.1
    rw [component_eq_app_σ] at h
    exact h
  obtain ⟨L, hL, hLg, hL₁⟩ := IsVerticalHomotopy.extend_one hq A.ι a₁ g hg hg₁
  refine ⟨ι₀ ≫ L, by rw [hL.ι₀_comp, ha₁], (hL.preserves_iff hq).2 ?_, ?_⟩
  · rw [hL₁]
    exact fun z hz ↦ ha' _ (hH₁ z.1 hz)
  · rw [← Category.assoc, ← ι₀_comp, Category.assoc, hLg, ← Category.assoc]
    conv_rhs => rw [← Category.id_comp a]
    congr 1
    rw [← cancel_mono A.ι, Category.assoc, Subcomplex.lift_ι, ← Category.assoc, ι₀_comp,
      Category.assoc, Category.id_comp]
    conv_rhs => rw [← Category.comp_id A.ι]
    congr 1
    ext : 1
    · rw [Category.assoc, lift_fst, ← Category.assoc, ι₀_comp, Category.assoc, hH₀,
        Category.comp_id, Category.id_comp]
    · rw [Category.assoc, lift_snd, ι₀_fst_assoc, Category.id_comp]

section Simplex

variable {n : ℕ}

/-- A part of a simplex with the last vertex has its degeneracies. -/
theorem range_ι₁_simplexToLast_le (A : (Δ[n] : SSet.{u}).Subcomplex)
    (hlast : stdSimplex.obj₀Equiv.symm (Fin.last n) ∈ A.obj (op ⦋0⦌)) :
    Subcomplex.range (ι₁ ≫ simplexToLast n) ≤ A := by
  rw [ι₁_simplexToLast]
  rintro d _ ⟨x, rfl⟩
  exact A.map (SimplexCategory.const d.unop ⦋0⦌ 0).op hlast

/-- **Extension from a part with the last vertex.** For a coCartesian fibration over `S × A`, with
`A` a part of a simplex stable under the contraction to the last vertex, maps over `S` that
preserve coCartesian edges extend from the part over a stable `A'` with the last vertex, with
parameters and relative to a subobject of them. -/
theorem exists_marked_extension_last {A : (Δ[n] : SSet.{u}).Subcomplex}
    (hA : Subcomplex.range (A.ι ▷ Δ[1] ≫ simplexToLast n) ≤ A) {π : E ⟶ S ⊗ (A : SSet.{u})}
    (hπ : IsCoCartesianFibration π) (hq : IsCoCartesianFibration q)
    (A' : (Δ[n] : SSet.{u}).Subcomplex)
    (hA' : Subcomplex.range (A'.ι ▷ Δ[1] ≫ simplexToLast n) ≤ A')
    (hlast : stdSimplex.obj₀Equiv.symm (Fin.last n) ∈ A'.obj (op ⦋0⦌)) (Z₀ : Z.Subcomplex)
    (a : ((A'.preimage (π ≫ snd _ _ ≫ A.ι)).unionProd Z₀ : SSet.{u}) ⟶ Y)
    (ha : a ≫ q = ((A'.preimage (π ≫ snd _ _ ≫ A.ι)).unionProd Z₀).ι ≫ fst E Z ≫ π ≫ fst _ _)
    (ha' : ∀ z : ((A'.preimage (π ≫ snd _ _ ≫ A.ι)).unionProd Z₀ : SSet.{u}) _⦋1⦌,
      IsCoCartesianEdge π z.1.1 → IsCoCartesianEdge q (a.app _ z)) :
    ∃ F : E ⊗ Z ⟶ Y, F ≫ q = fst E Z ≫ π ≫ fst _ _ ∧ PreservesCoCartesian π q F ∧
      ((A'.preimage (π ≫ snd _ _ ≫ A.ι)).unionProd Z₀).ι ≫ F = a := by
  let K : (S ⊗ (A : SSet.{u})) ⊗ Δ[1] ⟶ S ⊗ (A : SSet.{u}) := lift (fst _ _ ≫ fst _ _)
    (snd S (A : SSet.{u}) ▷ Δ[1] ≫ Subcomplex.lift (A.ι ▷ Δ[1] ≫ simplexToLast n) hA)
  refine exists_marked_extension_of_deformation hπ hq (fst S _) K (lift_fst _ _) ?_
    (A'.preimage (snd _ _ ≫ A.ι)) ?_ ?_ Z₀ a ha ha'
  · ext d ⟨s, x⟩
    · rfl
    · exact Subtype.ext
        (congrArg (fun φ : (Δ[n] : SSet.{u}) ⟶ Δ[n] ↦ φ.app d x.1) (ι₀_simplexToLast n))
  · rintro d _ ⟨⟨⟨⟨s, x⟩, hx⟩, t⟩, rfl⟩
    exact hA' d ⟨(⟨x.1, hx⟩, t), rfl⟩
  · rintro d _ ⟨⟨s, x⟩, rfl⟩
    exact range_ι₁_simplexToLast_le A' hlast d ⟨x.1, rfl⟩

end Simplex

end InfinityCat.Straightening
