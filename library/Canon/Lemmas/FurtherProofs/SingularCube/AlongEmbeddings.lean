/-
Parts of complexes made of finitely many groups, along embeddings of the places.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Total

/-!
# Parts of complexes along embeddings

Let groups `M v` and maps between them be given, and an embedding `g` of other places `w` into the
places `v`.  The part on the image of a finite set `S` is a complex, has no homology, or has the
homology `H`, if the same holds for the groups `M (g w)` and the part `S`.

## Main results

* `FurtherProofs.SingularCube.isExactOn_comp`: parts without homology.
* `FurtherProofs.SingularCube.IsComplexOn.comp`: parts that are complexes.
* `FurtherProofs.SingularCube.nonempty_homology_comp_equiv`: the homology of a part.
-/

open Finset

namespace FurtherProofs.SingularCube

variable {V W : Type*} {M : V → Type*} [∀ v, AddCommGroup (M v)]
  {f : ∀ v w, M v →+ M w} (g : W ↪ V) {S : Finset W}

theorem total_comp (x : ∀ v, M v) (w : V) :
    total f (S.map g) x w = ∑ v ∈ S, f (g v) w (x (g v)) := sum_map S g _

/-- The values of a function on the image of an embedding are free. -/
theorem exists_comp_eq (y : ∀ w, M (g w)) :
    ∃ x : ∀ v, M v, (∀ w, x (g w) = y w) ∧ ∀ v ∉ Set.range g, x v = 0 := by
  classical
  refine ⟨fun v => if h : ∃ w, g w = v then h.choose_spec ▸ y h.choose else 0, fun w => ?_,
    fun v hv => dif_neg hv⟩
  have h : ∃ w', g w' = g w := ⟨w, rfl⟩
  refine (dif_pos h).trans ?_
  have h1 : h.choose = w := g.injective h.choose_spec
  generalize h.choose_spec = e at *
  generalize h.choose = w' at *
  subst h1
  rfl

/-- The part of a complex on the image of an embedding. -/
theorem isExactOn_comp (h : IsExactOn f (S.map g)) :
    IsExactOn (fun v w => f (g v) (g w)) S := by
  intro x hx
  obtain ⟨x', hx', -⟩ := exists_comp_eq (M := M) g x
  obtain ⟨y, hy⟩ := h x' fun w' hw' => by
    obtain ⟨w, hw, rfl⟩ := mem_map.1 hw'
    rw [total_comp]
    simp only [hx']
    exact hx w hw
  refine ⟨fun w => y (g w), fun w hw => ?_⟩
  rw [← hx', ← hy _ (mem_map_of_mem g hw), total_comp]
  rfl

/-- If the maps go down, then the part on a lower set in a complex is a complex. -/
theorem IsComplexOn.comp [LE V] {T : Finset V} (h : IsComplexOn f T)
    (hf : ∀ v w, ¬w ≤ v → f v w = 0) (hS : S.map g ⊆ T)
    (h0 : ∀ v ∈ S, ∀ u ∈ T, u ≤ g v → u ∈ S.map g) :
    IsComplexOn (fun v w => f (g v) (g w)) S := by
  intro v hv w hw c
  rw [← h _ (hS (mem_map_of_mem g hv)) _ (hS (mem_map_of_mem g hw)) c,
    ← sum_subset hS fun u hu hu' => ?_, sum_map]
  rw [hf _ u fun h' => hu' (h0 v hv u hu h'), AddMonoidHom.zero_apply, map_zero]

/-- The homology of the part on the image of an embedding. -/
theorem nonempty_homology_comp_equiv (S : Finset W) :
    Nonempty (Homology f (S.map g) ≃+ Homology (fun v w => f (g v) (g w)) S) := by
  have ht (x : ∀ v, M v) (w : W) : total f (S.map g) x (g w) =
      total (fun v w => f (g v) (g w)) S (fun w => x (g w)) w := total_comp g x _
  let r : cycles f (S.map g) →+ cycles (fun v w => f (g v) (g w)) S :=
    { toFun := fun x => ⟨fun w => x.1 (g w), fun v hv => x.2.1 _ fun h => hv ((mem_map' g).1 h),
        fun w hw => by
          rw [← ht]
          exact x.2.2 _ (mem_map_of_mem g hw)⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hr : Function.Bijective r := by
    constructor
    · refine (injective_iff_map_eq_zero r).2 fun x hx => Subtype.ext (funext fun v => ?_)
      by_cases hv : v ∈ S.map g
      · obtain ⟨w, -, rfl⟩ := mem_map.1 hv
        exact congrFun (congrArg Subtype.val hx) w
      · exact x.2.1 v hv
    · intro y
      obtain ⟨x, hx, hx0⟩ := exists_comp_eq (M := M) g y.1
      refine ⟨⟨x, fun v hv => ?_, fun w hw' => ?_⟩, Subtype.ext (funext hx)⟩
      · by_cases h : v ∈ Set.range g
        · obtain ⟨w, rfl⟩ := h
          rw [hx, y.2.1 w fun h => hv (mem_map_of_mem g h)]
        · exact hx0 v h
      · obtain ⟨w, hw, rfl⟩ := mem_map.1 hw'
        rw [ht]
        simp only [hx]
        exact y.2.2 w hw
  refine ⟨QuotientAddGroup.congr _ _ (AddEquiv.ofBijective r hr) ?_⟩
  ext y
  constructor
  · rintro ⟨x, ⟨-, z, hz⟩, rfl⟩
    exact ⟨(r x).2.1, fun w => z (g w), fun w hw =>
      (ht z w).symm.trans (hz _ (mem_map_of_mem g hw))⟩
  · rintro ⟨-, z, hz⟩
    obtain ⟨x, rfl⟩ := hr.2 y
    obtain ⟨z', hz', -⟩ := exists_comp_eq (M := M) g z
    refine ⟨x, ⟨x.2.1, z', fun w hw' => ?_⟩, rfl⟩
    obtain ⟨w, hw, rfl⟩ := mem_map.1 hw'
    rw [ht]
    simp only [hz']
    exact hz w hw

end FurtherProofs.SingularCube
