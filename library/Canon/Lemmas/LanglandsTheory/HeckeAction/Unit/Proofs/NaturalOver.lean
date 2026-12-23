import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.BackLiftEquivalence
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareHomotopy
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.SheafClass

/-!
# Morphisms of prestacks of objects related over a map of operations

Two morphisms from one prestack in groupoids to the prestacks of objects over two operations are
related over a map of operations when maps over it join their values naturally.  The chosen
images give such a relation, relations compose and factor uniquely through one another, and
morphisms related over an identity pull classes of sheaves back equally.

## Main definitions and results

* `LanglandsTheory.Hecke.NatOver`, with `NatOver.transport`, `NatOver.comp`, `NatOver.factor`;
* `LanglandsTheory.Hecke.NatOver.pullbackClass_eq`
-/

universe u v

open CategoryTheory Simplicial Opposite SSet DerivedGeometry InfinityCat LanglandsSpectral

noncomputable section

namespace LanglandsTheory.Hecke

variable {k : Type u} [CommRing k] {B : Type (u + 1)} [Category.{v} B] {C : Type (u + 1)}
  [Category.{u} C] {p : C ⥤ B × CommAlgCat.{u} k}
  {hlift : ∀ (a : C) {d : B × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ}
  {hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g}
  {Z : ClassicalPrestack k} {ρ σ τ : B}

/-- **Maps over a map of operations join the values of two morphisms naturally.** -/
def NatOver (g : ρ ⟶ σ)
    (Ψ : Z.toBasedCategory ⥤ᵇ (operationFibre p hlift hfac ρ).toBasedCategory)
    (Ψ' : Z.toBasedCategory ⥤ᵇ (operationFibre p hlift hfac σ).toBasedCategory) : Prop :=
  ∃ m : ∀ a, (Ψ.obj a).1 ⟶ (Ψ'.obj a).1, (∀ a, IsMapOver p g (m a)) ∧
    ∀ ⦃a b⦄ (φ : a ⟶ b), (Ψ.map φ).1 ≫ m b = m a ≫ (Ψ'.map φ).1

variable {Ψ : Z.toBasedCategory ⥤ᵇ (operationFibre p hlift hfac ρ).toBasedCategory}
  {Ψ' : Z.toBasedCategory ⥤ᵇ (operationFibre p hlift hfac σ).toBasedCategory}
  {Ψ'' : Z.toBasedCategory ⥤ᵇ (operationFibre p hlift hfac τ).toBasedCategory}
  {f : ρ ⟶ σ} {g : σ ⟶ τ}

/-- The maps to the chosen images. -/
theorem NatOver.transport
    (Ψ : Z.toBasedCategory ⥤ᵇ (operationFibre p hlift hfac ρ).toBasedCategory) (f : ρ ⟶ σ) :
    NatOver f Ψ (Ψ.comp (operationTransport p hlift hfac f)) :=
  ⟨fun a => transportHom p hlift f (Ψ.obj a), fun a => isMapOver_transportHom hlift f (Ψ.obj a),
    fun _ _ φ => ((transportTransformation p hlift hfac f).naturality (Ψ.map φ) :)⟩

/-- Relations compose. -/
theorem NatOver.comp (h : NatOver f Ψ Ψ') (h' : NatOver g Ψ' Ψ'') :
    NatOver (f ≫ g) Ψ Ψ'' := by
  obtain ⟨m, hm, hn⟩ := h
  obtain ⟨m', hm', hn'⟩ := h'
  exact ⟨fun a => m a ≫ m' a, fun a => (hm a).comp (hm' a),
    fun a b φ => by rw [← Category.assoc, hn φ, Category.assoc, hn' φ, Category.assoc]⟩

/-- A relation over a map is one over an equal map. -/
theorem NatOver.congr {f' : ρ ⟶ σ} (e : f = f') (h : NatOver f Ψ Ψ') : NatOver f' Ψ Ψ' :=
  e ▸ h

/-- Two maps out of an object agree when they have one image and one composite with a map. -/
theorem hom_eq_of_comp_eq
    (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
      p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
    {a b c : C} (φ : a ⟶ b) {χ χ' : b ⟶ c} (h : p.map χ = p.map χ')
    (h' : φ ≫ χ = φ ≫ χ') : χ = χ' :=
  (hfac φ (φ ≫ χ') (p.map χ') (p.map_comp _ _).symm).unique ⟨h, h'⟩ ⟨rfl, rfl⟩

/-- **A relation over a composite factors through one over its first map.** -/
theorem NatOver.factor (h : NatOver f Ψ Ψ') {l : ρ ⟶ τ} (hl : NatOver l Ψ Ψ'')
    (e : f ≫ g = l) : NatOver g Ψ' Ψ'' := by
  subst e
  obtain ⟨m, hm, hn⟩ := h
  obtain ⟨m', hm', hn'⟩ := hl
  choose χ hχ _ using fun a => (hm a).existsUnique_factor hfac (hm' a)
  refine ⟨χ, fun a => (hχ a).1, fun a b φ => ?_⟩
  have hp : ∀ {a b : C} {ρ₀ σ₀ : B} {g₀ : ρ₀ ⟶ σ₀} {n : a ⟶ b}, IsMapOver p g₀ n →
      ∃ e : (p.obj a).2 = (p.obj b).2, (p.map n).2 = eqToHom e :=
    fun ⟨_, _, e, he⟩ => ⟨e, congrArg Prod.snd he⟩
  obtain ⟨ea, hma⟩ := hp (hm a)
  have hc : m a ≫ (Ψ'.map φ).1 ≫ χ b = m a ≫ χ a ≫ (Ψ''.map φ).1 := by
    rw [← Category.assoc, ← hn φ, Category.assoc, (hχ b).2, hn' φ, ← Category.assoc, (hχ a).2]
  refine hom_eq_of_comp_eq hfac (m a) (Prod.ext ?_ ?_) hc
  · obtain ⟨h₁, h₂, _, e₁⟩ := (hχ b).1
    obtain ⟨h₃, h₄, _, e₂⟩ := (hχ a).1
    rw [p.map_comp, p.map_comp, prod_comp_fst, prod_comp_fst, congrArg Prod.fst e₁,
      congrArg Prod.fst e₂, fiber_map_fst p (Ψ'.map φ), fiber_map_fst p (Ψ''.map φ)]
    simp
  · have h₂ := congrArg (fun w => (p.map w).2) hc
    simp only [p.map_comp, prod_comp_snd, hma] at h₂
    rw [p.map_comp, p.map_comp]
    simpa using (cancel_epi (eqToHom ea)).1 h₂

/-- A relation over an identity may be reversed. -/
theorem NatOver.symm {Ψ' : Z.toBasedCategory ⥤ᵇ (operationFibre p hlift hfac ρ).toBasedCategory}
    (h : NatOver (𝟙 ρ) Ψ Ψ') : NatOver (𝟙 ρ) Ψ' Ψ := by
  refine h.factor (g := 𝟙 ρ) (l := 𝟙 ρ) ⟨fun a => 𝟙 _, fun a => ?_, fun a b φ => ?_⟩
    (Category.id_comp _)
  · exact ⟨(Ψ.obj a).2, (Ψ.obj a).2, rfl, (p.map_id _).trans (Prod.ext (by simp) (by simp))⟩
  · rw [Category.comp_id, Category.id_comp]

/-- Morphisms related over an identity have a natural transformation over the algebras. -/
theorem NatOver.nonempty_hom
    {Ψ' : Z.toBasedCategory ⥤ᵇ (operationFibre p hlift hfac ρ).toBasedCategory}
    (h : NatOver (𝟙 ρ) Ψ Ψ') : Nonempty (Ψ ⟶ Ψ') := by
  obtain ⟨m, hm, hn⟩ := h
  refine ⟨{ app := fun a => ⟨m a, ?_⟩, naturality := fun a b φ => Subtype.ext (hn φ),
            isHomLift' := fun a => ?_ }⟩
  · obtain ⟨_, _, _, e⟩ := hm a
    exact IsHomLift.of_fac' _ _ _ (Ψ.obj a).2 (Ψ'.obj a).2
      ((congrArg Prod.fst e).trans (by simp))
  · obtain ⟨_, _, _, e⟩ := hm a
    exact IsHomLift.of_fac' _ _ _ (Ψ.w_obj a) (Ψ'.w_obj a)
      ((congrArg Prod.snd e).trans (by simp; rfl))

/-- **Morphisms related over an identity pull classes of sheaves back equally.** -/
theorem NatOver.pullbackClass_eq [Algebra ℚ k]
    {Ψ' : Z.toBasedCategory ⥤ᵇ (operationFibre p hlift hfac ρ).toBasedCategory}
    (h : NatOver (𝟙 ρ) Ψ Ψ')
    (c : Prestack.SheafClasses (operationFibre p hlift hfac ρ).deRham) :
    Prestack.pullbackClass (ClassicalPrestack.deRhamMap Ψ) c =
      Prestack.pullbackClass (ClassicalPrestack.deRhamMap Ψ') c := by
  obtain ⟨α⟩ := h.nonempty_hom
  obtain ⟨x, rfl⟩ := Prestack.exists_sheafClass_eq c
  rw [Prestack.pullbackClass_sheafClass, Prestack.pullbackClass_sheafClass]
  exact Prestack.sheafClass_eq_iff.2 (Prestack.nonempty_iso_underlyingPullback_of_homotopy
    (ClassicalPrestack.deRhamHomotopy α) (ClassicalPrestack.deRhamHomotopy_proj α)
    (ClassicalPrestack.ι₀_deRhamHomotopy α) (ClassicalPrestack.ι₁_deRhamHomotopy α) x)

end LanglandsTheory.Hecke

end
