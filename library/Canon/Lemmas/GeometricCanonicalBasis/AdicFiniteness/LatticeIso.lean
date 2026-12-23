import Canon.Lemmas.GeometricCanonicalBasis.AdicFiniteness.Lattice

/-!
# Lattices in isomorphic sheaves

An isomorphism of sheaves of `ℚ̄_ℓ`-modules takes lattices to lattices with the same reduction.

## Main definitions

* `AdicLattice.ofIso`: the image of a lattice under an isomorphism.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {ℓ : ℕ} [Fact ℓ.Prime] {X : Scheme.{u}} {O : Subring (PadicAlgCl ℓ)} {ϖ : PadicAlgCl ℓ}
  {L L' : AdicSheaf ℓ X}

/-- The image of a linear combination. -/
theorem AdicSheaf.app_constantCombination (f : L ⟶ L') {V : X.ProEtᵒᵖ} {n : ℕ}
    (a : Fin n → PadicAlgCl ℓ) (t : Fin n → L.val.obj V) : f.val.app V (constantCombination a t) =
      constantCombination a fun i ↦ f.val.app V (t i) :=
  (map_sum (f.val.app V).hom _ _).trans (Finset.sum_congr rfl fun _ _ ↦
    (f.val.app V).hom.map_smul _ _)

/-- Morphisms of sheaves commute with the multiplication by scalars. -/
theorem AdicSheaf.app_scalarEnd (f : L ⟶ L') {V : X.ProEtᵒᵖ} (a : PadicAlgCl ℓ) (t : L.val.obj V) :
    f.val.app V ((scalarEnd ℓ a L).val.app V t) = (scalarEnd ℓ a L').val.app V (f.val.app V t) :=
  (f.val.app V).hom.map_smul _ _

/-- On sections, an isomorphism of sheaves followed by its inverse is the identity. -/
theorem AdicSheaf.app_inv_app_hom (e : L ≅ L') {V : X.ProEtᵒᵖ} (s : L.val.obj V) :
    e.inv.val.app V (e.hom.val.app V s) = s :=
  congrArg (fun φ : L ⟶ L ↦ φ.val.app V s) e.hom_inv_id

/-- Morphisms of sheaves commute with the restriction of sections. -/
theorem AdicSheaf.app_map (f : L ⟶ L') {V W : X.ProEt} (g : W ⟶ V) (s : L.val.obj (op V)) :
    f.val.app (op W) (L.val.map g.op s) = L'.val.map g.op (f.val.app (op V) s) :=
  PresheafOfModules.naturality_apply f.val g.op s

open AdicSheaf (app_constantCombination app_scalarEnd app_inv_app_hom app_map)

/-- The image of a lattice under an isomorphism of sheaves. -/
def AdicLattice.ofIso (e : L ≅ L') (L₀ : AdicLattice O ϖ L) : AdicLattice O ϖ L' where
  obj V := (L₀.obj V).comap (e.inv.val.app (op V)).hom.toAddMonoidHom
  map_mem f s hs := (congrArg (· ∈ L₀.obj _) (app_map e.inv f s)).mpr (L₀.map_mem f hs)
  smul_mem ha s hs :=
    (congrArg (· ∈ L₀.obj _) ((e.inv.val.app _).hom.map_smul _ _)).mpr (L₀.smul_mem ha hs)
  mem_of_local hS h := L₀.mem_of_local hS fun V f hf ↦
    (congrArg (· ∈ L₀.obj _) (app_map e.inv f _)).mp (h f hf)
  exists_eq_combination {U} s := by
    obtain ⟨S, hS, h⟩ := L₀.exists_eq_combination (e.inv.val.app _ s)
    refine ⟨S, hS, fun V f hf ↦ ?_⟩
    obtain ⟨n, a, t, ht, h⟩ := h f hf
    refine ⟨n, a, fun i ↦ e.hom.val.app _ (t i),
      fun i ↦ (congrArg (· ∈ L₀.obj _) (app_inv_app_hom e _)).mpr (ht i), ?_⟩
    rw [← app_constantCombination, ← h]
    exact (app_inv_app_hom e.symm _).symm.trans (congrArg (e.hom.val.app _) (app_map e.inv f s))
  eq_zero_of_combination {U n a} ha t ht h i := by
    have := L₀.eq_zero_of_combination ha (t := fun i ↦ e.inv.val.app _ (t i)) ht
      ((app_constantCombination e.inv a t).symm.trans (by rw [h, map_zero])) i
    exact (app_inv_app_hom e.symm _).symm.trans ((congrArg (e.hom.val.app _) this).trans
      (map_zero _))
  existsUnique {U s} hs := by
    obtain ⟨t, ht, ht'⟩ := L₀.existsUnique (s := fun n ↦ e.inv.val.app _ (s n)) hs
    refine ⟨fun n ↦ e.hom.val.app _ (t n), fun n ↦
      ⟨(congrArg (· ∈ L₀.obj _) (app_inv_app_hom e _)).mpr (ht n).1, ?_⟩, fun t₁ ht₁ ↦ ?_⟩
    · refine (congrArg (e.hom.val.app _) (ht n).2).trans ((map_add _ _ _).trans ?_)
      exact congrArg₂ (· + ·) (app_inv_app_hom e.symm _) (app_scalarEnd e.hom ϖ _)
    · have := ht' (fun n ↦ e.inv.val.app _ (t₁ n)) fun n ↦ ⟨(ht₁ n).1,
        (congrArg (e.inv.val.app _) (ht₁ n).2).trans ((map_add _ _ _).trans
          (congrArg (e.inv.val.app _ (s n) + ·) (app_scalarEnd e.inv ϖ _)))⟩
      rw [← this]
      exact funext fun n ↦ (app_inv_app_hom e.symm _).symm

/-- The image of a lattice under an isomorphism of sheaves has the same reduction. -/
theorem AdicLattice.IsReduction.ofIso (e : L ≅ L') {L₀ : AdicLattice O ϖ L}
    {G : Sheaf (Scheme.ProEt.topology X) AddCommGrpCat.{u + 1}}
    {π : ∀ U : X.ProEt, L₀.obj U →+ G.obj.obj (op U)} (hπ : L₀.IsReduction π) :
    (L₀.ofIso e).IsReduction fun U ↦ (π U).comp
      ((e.inv.val.app (op U)).hom.toAddMonoidHom.addSubgroupComap (L₀.obj U)) where
  naturality {U V} f s := (congrArg (π V) (Subtype.ext (app_map e.inv f s.1))).trans
    (hπ.naturality f ⟨_, s.2⟩)
  eq_zero_iff {U} s := by
    refine (hπ.eq_zero_iff ⟨_, s.2⟩).trans ⟨?_, ?_⟩
    · rintro ⟨t, ht, h⟩
      refine ⟨e.hom.val.app _ t, (congrArg (· ∈ L₀.obj _) (app_inv_app_hom e _)).mpr ht, ?_⟩
      exact (app_inv_app_hom e.symm _).symm.trans ((congrArg (e.hom.val.app _) h).trans
        (app_scalarEnd e.hom ϖ t))
    · rintro ⟨t, ht, h⟩
      exact ⟨e.inv.val.app _ t, ht, (congrArg (e.inv.val.app _) h).trans (app_scalarEnd e.inv ϖ t)⟩
  exists_eq {U} g := by
    obtain ⟨S, hS, h⟩ := hπ.exists_eq g
    refine ⟨S, hS, fun V f hf ↦ ?_⟩
    obtain ⟨s, hs⟩ := h f hf
    refine ⟨⟨e.hom.val.app _ s.1, (congrArg (· ∈ L₀.obj _) (app_inv_app_hom e _)).mpr s.2⟩, ?_⟩
    exact (congrArg (π V) (Subtype.ext (app_inv_app_hom e s.1))).trans hs

end ComparisonTheorems.GeometricCanonicalBasis
