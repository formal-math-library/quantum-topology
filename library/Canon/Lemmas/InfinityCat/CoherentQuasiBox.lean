import Canon.Lemmas.InfinityCat.CoherentBox
import Canon.Lemmas.SSet.EdgeExtension.Basic

/-!
# Boxes of chains of paths in quasicategories

A map to a quasicategory from the box of chains of paths from `z` to `t` whose missing face is
the face of the chains that avoid `o` extends to all chains when it sends the edge from the path
through all elements but `o` to the path through all elements to an invertible edge: the
inclusion of the box is a retract of a pushout-product with the vertex `1` of `Δ[1]`, and every
new simplex of the product ends over that edge.

## Main result

* `CoherentNerve.Chains.exists_extension_of_innerBox_of_invertible`.
-/

universe v

open CategoryTheory Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory

namespace CoherentNerve.Chains

variable {J : Type v} [LinearOrder J]

/-- Every map to a quasicategory from the box of chains of paths from `z` to `t` whose missing
face is the face of the chains that avoid `o` extends to all chains, if there is another element
strictly between `z` and `t` and the edge from the path through all elements but `o` to the path
through all elements goes to an invertible edge. -/
theorem exists_extension_of_innerBox_of_invertible {z o t : J} (hzo : z < o) (hot : o < t)
    (hne : ∃ c, z < c ∧ c < t ∧ c ≠ o) {K : SSet.{v}} [Quasicategory K]
    (g : (innerBox z o t : SSet.{v}) ⟶ K)
    (hedge : ∀ x : (innerBox z o t : SSet.{v}) _⦋1⦌,
      (∀ y, y ∈ (x.1.obj 0).I ↔ z ≤ y ∧ y ≤ t ∧ y ≠ o) →
      (∀ y, y ∈ (x.1.obj 1).I ↔ z ≤ y ∧ y ≤ t) → Nonempty (Edge.mk' (g.app _ x)).InvStruct) :
    ∃ φ : Chains z t ⟶ K, (innerBox z o t).ι ≫ φ = g := by
  classical
  let A := sideFaces z z o t
  let U : (Δ[1] ⊗ Chains z t : SSet.{v}).Subcomplex := Subcomplex.unionProd Λ[1, 1] A
  let s : Chains z t ⟶ Δ[1] ⊗ Chains z t := lift (indicator o z t) (𝟙 _)
  let r : Δ[1] ⊗ Chains z t ⟶ Chains z t := lift (snd _ _) (fst _ _) ≫ toggleMap hzo hot
  have hsr : s ≫ r = 𝟙 _ := by
    rw [← Category.assoc, comp_lift, lift_fst, lift_snd, lift_indicator_toggleMap]
  have hs : ∀ (d : SimplexCategoryᵒᵖ) (x : (Chains z t).obj d),
      x ∈ (innerBox z o t).obj d → s.app d x ∈ U.obj d := by
    intro d x hx
    refine (Subcomplex.mem_unionProd_iff _ _ _).2 ?_
    rcases hx with ⟨c, h₁, h₂, h₃, hx⟩ | ⟨c, h₁, h₂, hx⟩
    · exact Or.inl (Or.inl ⟨c, h₁, h₂, h₃, hx⟩)
    · by_cases hc : c = o
      · subst hc
        refine Or.inr ((mem_horn_one_iff 1 _).2 fun l => ?_)
        change stdSimplex.asOrderHom ((indicator c z t).app d x) l = 1
        rw [asOrderHom_indicator_app, if_pos (hx l)]
      · exact Or.inl (Or.inr ⟨c, h₁, h₂, hc, hx⟩)
  have hr : ∀ (d : SimplexCategoryᵒᵖ) (x : (Δ[1] ⊗ Chains z t : SSet.{v}).obj d),
      x ∈ U.obj d → r.app d x ∈ (innerBox z o t).obj d := by
    intro d x hx
    rcases (Subcomplex.mem_unionProd_iff _ _ x).1 hx with (⟨c, h₁, h₂, h₃, hs⟩ |
      ⟨c, h₁, h₂, h₃, hs⟩) | h
    · exact Or.inl ⟨c, h₁, h₂, h₃, toggleMap_app_mem_avoid hzo hot h₃ (x.2, x.1) hs⟩
    · exact Or.inr ⟨c, h₁, h₂, toggleMap_app_mem_through hzo hot h₃ (x.2, x.1) hs⟩
    · refine Or.inr ⟨o, hzo, hot, fun l => ?_⟩
      exact Or.inr ⟨rfl, (mem_horn_one_iff 1 _).1 h l⟩
  let r' : (U : SSet.{v}) ⟶ (innerBox z o t : SSet.{v}) :=
    Subcomplex.lift (U.ι ≫ r) (by rintro d _ ⟨x, rfl⟩; exact hr d x.1 x.2)
  have hA : ∀ w : (Chains z t) _⦋0⦌, w ∈ A.obj (op ⦋0⦌) := by
    intro w
    obtain ⟨c, h₁, h₂, h₃⟩ := hne
    by_cases hc : c ∈ (w.obj 0).I
    · exact Or.inr ⟨c, h₁, h₂, h₃, fun l => by fin_cases l; exact hc⟩
    · exact Or.inl ⟨c, h₁, h₂, h₃, fun l => by fin_cases l; exact hc⟩
  obtain ⟨φ, hφ⟩ := EdgeExtension.exists_extension hA (r' ≫ g) fun n b _ hb x hx₀ hx₁ hx₂ => by
    have hlast : ∀ c, z < c → c < t → c ≠ o → c ∈ (b.obj (Fin.last (n + 1))).I := by
      intro c h₁ h₂ h₃
      by_contra hc
      exact hb (Or.inl ⟨c, h₁, h₂, h₃, fun l hl =>
        hc ((b.map (homOfLE (Fin.le_last l))).1.1.1 hl)⟩)
    have hI : ∀ l, ((r'.app _ x).1.obj l).I =
        {y | y ∈ (b.obj (Fin.last (n + 1))).I ∧ y ≠ o} ∪
          {y | y = o ∧ stdSimplex.asOrderHom x.1.1 l = 1} := by
      intro l
      refine (toggleMap_app_obj hzo hot (x.1.2, x.1.1) l).trans ?_
      rw [hx₂]
      rfl
    have hmem : ∀ y, y ∈ (b.obj (Fin.last (n + 1))).I ∧ y ≠ o ↔ z ≤ y ∧ y ≤ t ∧ y ≠ o := by
      refine fun y => ⟨fun ⟨h, h'⟩ => ⟨(b.obj _).left_le y h, (b.obj _).le_right y h, h'⟩,
        fun ⟨h₁, h₂, h₃⟩ => ⟨?_, h₃⟩⟩
      rcases eq_or_lt_of_le h₁ with rfl | h₁
      · exact (b.obj _).left
      rcases eq_or_lt_of_le h₂ with rfl | h₂
      · exact (b.obj _).right
      exact hlast y h₁ h₂ h₃
    refine hedge (r'.app _ x) (fun y => ?_) fun y => ?_
    · rw [hI 0, hx₀]
      simp only [Set.mem_union, Set.mem_ofPred_eq, Fin.zero_ne_one, and_false, or_false]
      exact hmem y
    · rw [hI 1, hx₁]
      simp only [Set.mem_union, Set.mem_ofPred_eq, and_true]
      rw [hmem y]
      constructor
      · rintro (⟨h₁, h₂, -⟩ | rfl)
        · exact ⟨h₁, h₂⟩
        · exact ⟨hzo.le, hot.le⟩
      · rintro ⟨h₁, h₂⟩
        by_cases hy : y = o
        · exact Or.inr hy
        · exact Or.inl ⟨h₁, h₂, hy⟩
  refine ⟨s ≫ φ, ?_⟩
  let s' : (innerBox z o t : SSet.{v}) ⟶ (U : SSet.{v}) :=
    Subcomplex.lift ((innerBox z o t).ι ≫ s) (by rintro d _ ⟨x, rfl⟩; exact hs d x.1 x.2)
  have h₁ : s' ≫ U.ι = (innerBox z o t).ι ≫ s := rfl
  have h₂ : s' ≫ r' = 𝟙 _ := by
    rw [← cancel_mono (innerBox z o t).ι]
    change (s' ≫ U.ι) ≫ r = _
    rw [h₁, Category.assoc, hsr, Category.comp_id, Category.id_comp]
  rw [← Category.assoc, ← h₁, Category.assoc, hφ, ← Category.assoc, h₂, Category.id_comp]

end CoherentNerve.Chains
