import Canon.Lemmas.InfinityCat.LocalObjects.Calculus
import Canon.Lemmas.InfinityCat.LocalObjects.Cone

/-!
# Families of lifts of a cocone

Let `π` lift homotopies from the end `1` and let the base of the cone on `U` be orthogonal to `π`
over a cocone `h` with vertex `x`.  A family of lifts of the diagram of `h` then extends to a family
of lifts of `h`, and the family of vertices is unique up to homotopy.

## Main results

* `InfinityCat.IsOrth.whiskerLeft`: orthogonality in families.
* `InfinityCat.IsOrth.exists_cocone_lift`: families of lifts of a cocone.
* `InfinityCat.IsOrth.exists_vertex_homotopy`: their vertices are unique up to homotopy.
* `InfinityCat.LiftsHomotopiesFromOne.exists_start_homotopy`: two lifts of a homotopy with the same
  end have homotopic starts.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {R C A W U V : SSet.{u}} {π : R ⟶ C}

/-- Orthogonality holds in families. -/
theorem IsOrth.whiskerLeft {p : W ⟶ C} {i : A ⟶ W} (hi : IsOrth π p i) (Y : SSet.{u}) :
    IsOrth π (snd Y W ≫ p) (Y ◁ i) := by
  intro N M g₁ g₂ h₁ h₂ h
  let M' : (N ⊗ Y).Subcomplex := M.preimage (fst N Y)
  let t : (M' : SSet.{u}) ⟶ (M : SSet.{u}) := Subcomplex.fromPreimage M (fst N Y)
  have ht : t ≫ M.ι = M'.ι ≫ fst N Y := rfl
  let s : (M' : SSet.{u}) ⊗ W ⟶ (M : SSet.{u}) ⊗ (Y ⊗ W) :=
    lift (fst _ _ ≫ t) (lift (fst _ _ ≫ M'.ι ≫ snd N Y) (snd _ _))
  let s' : (M : SSet.{u}) ⊗ Y ⟶ (M' : SSet.{u}) := Subcomplex.lift (M.ι ▷ Y) (by
    rintro d _ ⟨x, rfl⟩
    exact x.1.2)
  obtain ⟨g, hg₁, hg₂, hg⟩ := hi M' ((α_ _ _ _).hom ≫ g₁) (s ≫ g₂)
    (by rw [Category.assoc, h₁]; rfl) (by rw [Category.assoc, h₂]; rfl) (by
      have e : M'.ι ▷ A ≫ (α_ N Y A).hom = lift (fst _ _ ≫ t)
        (lift (fst _ _ ≫ M'.ι ≫ snd N Y) (snd _ _)) ≫ M.ι ▷ (Y ⊗ A) := rfl
      rw [reassoc_of% e, h]
      rfl)
  refine ⟨(α_ _ _ _).inv ≫ g, ?_, ?_, by rw [Category.assoc, hg]; rfl⟩
  · rw [associator_inv_naturality_right_assoc, hg₁, Iso.inv_hom_id_assoc]
  · have e : M.ι ▷ (Y ⊗ W) ≫ (α_ N Y W).inv = (α_ _ _ _).inv ≫ s' ▷ W ≫ M'.ι ▷ W := rfl
    rw [reassoc_of% e, hg₂]
    rfl

section Cocone

variable {h : U ⊗ Δ[1] ⟶ C} {x : C _⦋0⦌} {hx : ι₁ ≫ h = SSet.const x} {N : SSet.{u}}

/-- A family of lifts of the diagram of a cocone extends to one of the cocone, if the base of its
cone is orthogonal. -/
theorem IsOrth.exists_cocone_lift (hO : IsOrth π (coneDesc h x hx) (coneBase U)) (g : N ⊗ U ⟶ R)
    (hg : g ≫ π = snd _ _ ≫ ι₀ ≫ h) :
    ∃ (k : (N ⊗ U) ⊗ Δ[1] ⟶ R) (v : N ⟶ R), k ≫ π = snd N U ▷ Δ[1] ≫ h ∧ v ≫ π = SSet.const x ∧
      ι₀ ≫ k = g ∧ ι₁ ≫ k = fst _ _ ≫ v := by
  obtain ⟨l, hl, hlπ⟩ := (hO.whiskerLeft N).exists_lift g (by
    rw [hg, whiskerLeft_snd_assoc, coneBase_coneDesc])
  refine ⟨(α_ _ _ _).hom ≫ N ◁ pushout.inl _ _ ≫ l,
    lift (𝟙 N) (stdSimplex.isTerminalObj₀.from N) ≫ N ◁ conePoint U ≫ l, ?_, ?_, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, hlπ, whiskerLeft_snd_assoc, coneDesc, pushout.inl_desc]
    rfl
  · rw [Category.assoc, Category.assoc, hlπ, whiskerLeft_snd_assoc, lift_snd_assoc, conePoint,
      coneDesc, pushout.inr_desc, comp_const]
  · have e : (ι₀ : N ⊗ U ⟶ _) ≫ (α_ N U Δ[1]).hom = N ◁ ι₀ := rfl
    rw [reassoc_of% e, ← whiskerLeft_comp_assoc]
    exact hl
  · have e : (ι₁ : N ⊗ U ⟶ _) ≫ (α_ N U Δ[1]).hom = N ◁ ι₁ := rfl
    rw [reassoc_of% e, ← whiskerLeft_comp_assoc, pushout.condition, whiskerLeft_comp_assoc]
    rfl

/-- The vertices of two families of lifts of a cocone are homotopic when their diagrams are. -/
theorem IsOrth.exists_vertex_homotopy (hO : IsOrth π (coneDesc h x hx) (coneBase U))
    {k₀ k₁ : (N ⊗ U) ⊗ Δ[1] ⟶ R} {v₀ v₁ : N ⟶ R} (hk₀ : k₀ ≫ π = snd N U ▷ Δ[1] ≫ h)
    (hk₁ : k₁ ≫ π = snd N U ▷ Δ[1] ≫ h) (hv₀ : ι₁ ≫ k₀ = fst _ _ ≫ v₀)
    (hv₁ : ι₁ ≫ k₁ = fst _ _ ≫ v₁) (hx₀ : v₀ ≫ π = SSet.const x) (hx₁ : v₁ ≫ π = SSet.const x)
    (H : (N ⊗ U) ⊗ Δ[1] ⟶ R) (hH : H ≫ π = fst _ _ ≫ snd _ _ ≫ ι₀ ≫ h) (hH₀ : ι₀ ≫ H = ι₀ ≫ k₀)
    (hH₁ : ι₁ ≫ H = ι₀ ≫ k₁) :
    ∃ G : N ⊗ Δ[1] ⟶ R, ι₀ ≫ G = v₀ ∧ ι₁ ≫ G = v₁ ∧ G ≫ π = SSet.const x := by
  have sq : IsPushout (N ◁ (ι₁ : U ⟶ _)) (N ◁ stdSimplex.isTerminalObj₀.from U)
      (N ◁ pushout.inl _ _) (N ◁ conePoint U) :=
    (IsPushout.of_hasPushout (ι₁ : U ⟶ U ⊗ Δ[1]) (stdSimplex.isTerminalObj₀.from U)).map
      (tensorLeft N)
  have key : ∀ {k : (N ⊗ U) ⊗ Δ[1] ⟶ R} {v : N ⟶ R}, k ≫ π = snd N U ▷ Δ[1] ≫ h →
      ι₁ ≫ k = fst _ _ ≫ v → v ≫ π = SSet.const x → ∃ l : N ⊗ cone U ⟶ R,
        N ◁ coneBase U ≫ l = ι₀ ≫ k ∧ N ◁ conePoint U ≫ l = fst _ _ ≫ v ∧
          l ≫ π = snd _ _ ≫ coneDesc h x hx := by
    intro k v hk hv hx'
    have hw : N ◁ (ι₁ : U ⟶ _) ≫ (α_ _ _ _).inv ≫ k =
        N ◁ stdSimplex.isTerminalObj₀.from U ≫ fst _ _ ≫ v := by
      rw [whiskerLeft_fst_assoc, ← hv]
      rfl
    refine ⟨sq.desc ((α_ _ _ _).inv ≫ k) (fst _ _ ≫ v) hw, ?_, sq.inr_desc _ _ _, ?_⟩
    · rw [coneBase, whiskerLeft_comp_assoc, sq.inl_desc]
      rfl
    · refine sq.hom_ext ?_ ?_
      · rw [sq.inl_desc_assoc, Category.assoc, hk, whiskerLeft_snd_assoc, coneDesc,
          pushout.inl_desc]
        rfl
      · rw [sq.inr_desc_assoc, Category.assoc, hx', whiskerLeft_snd_assoc, conePoint, coneDesc,
          pushout.inr_desc, comp_const, comp_const]
  obtain ⟨l₀, hb₀, hp₀, hl₀⟩ := key hk₀ hv₀ hx₀
  obtain ⟨l₁, hb₁, hp₁, hl₁⟩ := key hk₁ hv₁ hx₁
  obtain ⟨K, hK₀, hK₁, -, hK⟩ := (hO.whiskerLeft N).exists_homotopy l₀ l₁ hl₀ hl₁ H
    (by rw [hH, whiskerLeft_snd_assoc, coneBase_coneDesc]) (by rw [hH₀, hb₀]) (by rw [hH₁, hb₁])
  let t : N ⟶ N ⊗ cone U := lift (𝟙 N) (stdSimplex.isTerminalObj₀.from N) ≫ N ◁ conePoint U
  have ht : ∀ {l : N ⊗ cone U ⟶ R} {v : N ⟶ R}, N ◁ conePoint U ≫ l = fst _ _ ≫ v →
      t ≫ l = v := fun hl => by
    rw [Category.assoc, hl, lift_fst_assoc, Category.id_comp]
  refine ⟨t ▷ Δ[1] ≫ K, ?_, ?_, ?_⟩
  · rw [ι₀_comp_assoc, hK₀, ht hp₀]
  · rw [ι₁_comp_assoc, hK₁, ht hp₁]
  · rw [Category.assoc, hK, whiskerRight_fst_assoc, Category.assoc, whiskerLeft_snd_assoc,
      conePoint, coneDesc, pushout.inr_desc]
    simp only [comp_const]

end Cocone

/-- Two lifts of a homotopy with the same end have homotopic starts. -/
theorem LiftsHomotopiesFromOne.exists_start_homotopy (hπ : LiftsHomotopiesFromOne π)
    {c : V ⊗ Δ[1] ⟶ C} {k₀ k₁ : V ⊗ Δ[1] ⟶ R} (hk₀ : k₀ ≫ π = c) (hk₁ : k₁ ≫ π = c)
    (h : ι₁ ≫ k₀ = ι₁ ≫ k₁) :
    ∃ H : V ⊗ Δ[1] ⟶ R, ι₀ ≫ H = ι₀ ≫ k₀ ∧ ι₁ ≫ H = ι₀ ≫ k₁ ∧ H ≫ π = fst _ _ ≫ ι₀ ≫ c := by
  obtain ⟨K, hK₀, hK₁, -, hK⟩ := (hπ.isOrth_ι₁ c).exists_homotopy k₀ k₁ hk₀ hk₁
    (fst _ _ ≫ ι₁ ≫ k₀) (by simp only [Category.assoc, hk₀]) (ι₀_fst_assoc _ _)
    (by rw [ι₁_fst_assoc, h])
  refine ⟨ι₀ ▷ Δ[1] ≫ K, ?_, ?_, ?_⟩
  · rw [ι₀_comp_assoc, hK₀]
  · rw [ι₁_comp_assoc, hK₁]
  · rw [Category.assoc, hK, whiskerRight_fst_assoc]

end InfinityCat
