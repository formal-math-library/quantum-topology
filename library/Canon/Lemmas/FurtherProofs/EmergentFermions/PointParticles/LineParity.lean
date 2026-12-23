import Canon.Lemmas.FurtherProofs.EmergentFermions.Delooping.Points
import Canon.Lemmas.FurtherProofs.EmergentFermions.NormalForm.Squares
import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.Equivariantization

/-!
# The parity of an endomorphism in the delooping of a fermion

An endomorphism of an object of the delooping of a fermion is a sum of lines. Its parity is the
identity on the lines isomorphic to the unit and `-1` on the others.

## Main results

* `FurtherProofs.EmergentFermions.FermionDelooping.exists_parity`
-/

universe w v u

open CategoryTheory MonoidalCategory Limits Bicategory

namespace FurtherProofs.EmergentFermions

variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] {F : FermionLines M}

/-- Morphisms between different lines are zero. -/
theorem FermionLines.eq_zero_of_ne [TensorCat.IsFusion ℂ M] {a b : ZMod 2} (h : a ≠ b)
    (f : F.line a ⟶ F.line b) : f = 0 := by
  have := TensorCat.simple_unit_of_isSemisimple ℂ (C := M)
  have := F.simple_line a
  have := F.simple_line b
  by_contra hf
  have := (TensorCat.linearIsFiniteSemisimple_of_isFiniteAbelian ℂ M).isIso_of_ne_zero hf
  obtain rfl | rfl := bit_cases a <;> obtain rfl | rfl := bit_cases b
  · exact h rfl
  · exact F.isEmpty_iso.false ((asIso f).symm ≪≫ F.unit.symm)
  · exact F.isEmpty_iso.false (asIso f ≪≫ F.unit.symm)
  · exact h rfl

namespace FermionDelooping

open StepDelooping

variable [MonoidalPreadditive M] [MonoidalLinear ℂ M] [TensorCat.IsFusion ℂ M] {K : Type w}
  [Group K] {c : CentralInvolution K} {x : FermionDelooping F c}

/-- An endomorphism of an object is a sum of lines. -/
theorem exists_lines (hF : F.IsIsing) (hc : c.elt ≠ 1) (f : x ⟶ x) :
    ∃ (n : ℕ) (a : Fin n → ZMod 2) (r : ∀ j, Hom.obj f ⟶ F.line (a j))
      (i : ∀ j, F.line (a j) ⟶ Hom.obj f), ∑ j, r j ≫ i j = 𝟙 (Hom.obj f) := by
  have := (isFiniteSemisimple_hom hc x x).1
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := IsPresemisimple.isSemisimpleObject f
  have h (j : Fin n) : ∃ a, Nonempty (Hom.obj (S j) ≅ F.line a) := by
    obtain ⟨⟨i⟩⟩ | ⟨⟨i⟩⟩ := (isFermion_loop hF hc x).iso_of_simple (S j) (hS j)
    · exact ⟨0, ⟨(forget x x).mapIso i ≪≫ F.unit⟩⟩
    · exact ⟨1, ⟨(forget x x).mapIso i⟩⟩
  choose a ha using h
  refine ⟨n, a, fun j => mor (e.inv ≫ b.π j) ≫ (ha j).some.hom,
    fun j => (ha j).some.inv ≫ mor (b.ι j ≫ e.hom), ?_⟩
  have h : ∑ j, (e.inv ≫ b.π j) ≫ b.ι j ≫ e.hom = 𝟙 f := by
    simp_rw [Category.assoc, ← Category.assoc (b.π _)]
    rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, IsBilimit.total hb, Category.id_comp,
      e.inv_hom_id]
  have h' := congrArg (forget x x).map h
  rw [Functor.map_sum, (forget x x).map_id] at h'
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h'
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc _ _))

/-- Morphisms to an endomorphism of an object, tensored with an object, agree if they do on its
lines. -/
theorem whiskerLeft_ext_lines (hF : F.IsIsing) (hc : c.elt ≠ 1) (f : x ⟶ x) {A Y : M}
    {η θ : Y ⟶ A ⊗ Hom.obj f}
    (h : ∀ {a : ZMod 2} (ξ : Hom.obj f ⟶ F.line a), η ≫ A ◁ ξ = θ ≫ A ◁ ξ) : η = θ := by
  obtain ⟨n, a, r, i, hs⟩ := exists_lines hF hc f
  have e (ζ : Y ⟶ A ⊗ Hom.obj f) : ζ = ∑ j, (ζ ≫ A ◁ r j) ≫ A ◁ i j := by
    have e' := congrArg (ζ ≫ A ◁ ·) hs
    simp only [MonoidalCategory.whiskerLeft_id, Category.comp_id, whiskerLeft_sum,
      Preadditive.comp_sum, MonoidalCategory.whiskerLeft_comp] at e'
    simpa using e'.symm
  rw [e η, e θ]
  simp only [h]

/-- Morphisms to an endomorphism of an object agree if they do on its lines. -/
theorem hom_ext_lines (hF : F.IsIsing) (hc : c.elt ≠ 1) (f : x ⟶ x) {Y : M}
    {η θ : Y ⟶ Hom.obj f} (h : ∀ {a : ZMod 2} (ξ : Hom.obj f ⟶ F.line a), η ≫ ξ = θ ≫ ξ) :
    η = θ := by
  refine (cancel_mono (MonoidalCategory.leftUnitor (Hom.obj f)).inv).1
    (whiskerLeft_ext_lines hF hc f fun ξ => ?_)
  rw [Category.assoc, Category.assoc, ← MonoidalCategory.leftUnitor_inv_naturality, reassoc_of% h]

/-- The parity of the endomorphisms of an object: it is the sign of a line on morphisms to it. -/
theorem exists_parity (hF : F.IsIsing) (hc : c.elt ≠ 1) (x : FermionDelooping F c) :
    ∃ p : ∀ f : EndMonoidal x, f ⟶ f, IsParity p ∧
      ∀ f {a : ZMod 2} (ξ : Hom.obj f ⟶ F.line a), mor (p f) ≫ ξ = sign a • ξ := by
  choose n a r i h using exists_lines (x := x) hF hc
  let p (f : EndMonoidal x) : Hom.obj f ⟶ Hom.obj f := ∑ j, sign (a f j) • r f j ≫ i f j
  have hp (f : EndMonoidal x) {b : ZMod 2} (ξ : Hom.obj f ⟶ F.line b) : p f ≫ ξ = sign b • ξ := by
    have e (j) : (sign (a f j) • r f j ≫ i f j) ≫ ξ = sign b • (r f j ≫ i f j) ≫ ξ := by
      by_cases hj : a f j = b
      · subst hj
        rw [Linear.smul_comp]
      · rw [Linear.smul_comp, Category.assoc, F.eq_zero_of_ne hj (i f j ≫ ξ), comp_zero, smul_zero,
          smul_zero]
    simp only [p, Preadditive.sum_comp, e, ← Finset.smul_sum]
    rw [← Preadditive.sum_comp, h, Category.id_comp]
  refine ⟨p, ⟨fun {f g} η =>
      hom_ext_lines hF hc g (η := mor η ≫ p g) (θ := p f ≫ mor η) fun ξ => ?_,
    hom_ext_lines hF hc (𝟙 x) (η := p (𝟙 x)) (θ := 𝟙 (𝟙_ M)) fun {b} ξ => ?_, fun f hf hf' =>
      hom_ext_lines hF hc f (η := p f) (θ := -𝟙 (Hom.obj f)) fun {b} ξ => ?_⟩, hp⟩
  · rw [Category.assoc, Category.assoc, hp, hp, Linear.comp_smul]
  · refine (hp _ ξ).trans (Eq.trans ?_ (Category.id_comp (X := 𝟙_ M) ξ).symm)
    obtain rfl | rfl := bit_cases b
    · rw [sign_zero, one_smul]
    · have hξ : ξ = 0 := (cancel_epi F.unit.inv).1
        ((F.eq_zero_of_ne zero_ne_one (F.unit.inv ≫ ξ)).trans comp_zero.symm)
      rw [hξ, smul_zero]
  · obtain ⟨i⟩ := ((isFermion_loop hF hc x).iso_of_simple f hf).resolve_left fun ⟨i⟩ => hf'.false i
    let j : Hom.obj f ≅ F.line 1 := morIso i
    rw [hp, Preadditive.neg_comp, Category.id_comp]
    obtain rfl | rfl := bit_cases b
    · have hξ : ξ = 0 := (cancel_epi j.inv).1
        ((F.eq_zero_of_ne one_ne_zero (j.inv ≫ ξ)).trans comp_zero.symm)
      rw [hξ, smul_zero, neg_zero]
    · rw [sign_one, neg_one_smul]

end FermionDelooping

end FurtherProofs.EmergentFermions
