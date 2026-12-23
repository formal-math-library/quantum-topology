/-
Automorphisms acting on second group homology; inner ones act as the identity.
-/
import Mathlib.RepresentationTheory.Homological.GroupHomology.Functoriality
import Mathlib.Algebra.Group.Action.End

/-!
# Conjugation on second group homology

With trivial coefficients, the map induced on `H₂` by a conjugation is the identity, by the chain
homotopy `[a|b] ↦ [g|a'|b'] - [a|g|b'] + [a|b|g]`, where `a' = g⁻¹ a g`.  The induced maps of a
composite and of the identity are recorded in the form that the trivial coefficients need.
-/

open CategoryTheory Finsupp

namespace groupHomology

variable {G : Type} [Group G]

/-- The identity of `ℤ`, seen as a map of trivial representations over a homomorphism of
groups. -/
def trivialResHom {G H : Type} [Group G] [Group H] (f : G →* H) :
    Rep.trivial ℤ G ℤ ⟶ Rep.res f (Rep.trivial ℤ H ℤ) :=
  Rep.ofHom ⟨LinearMap.id, fun _ => rfl⟩

/-- The boundary of a three-simplex with trivial coefficients. -/
theorem d₃₂_trivial_single (x y z : G) (r : ℤ) :
    d₃₂ (Rep.trivial ℤ G ℤ) (single (x, y, z) r) =
      single (y, z) r - single (x * y, z) r + single (x, y * z) r - single (x, y) r := by
  erw [d₃₂_single]
  rfl

/-- The chain homotopy between conjugation by `g` and the identity, in degree two. -/
noncomputable def conjHomotopy₂ (g : G) : (G × G →₀ ℤ) →ₗ[ℤ] (G × G × G →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun p => single (g, g⁻¹ * p.1 * g, g⁻¹ * p.2 * g) (1 : ℤ) -
    single (p.1, g, g⁻¹ * p.2 * g) 1 + single (p.1, p.2, g) 1

/-- The chain homotopy between conjugation by `g` and the identity, in degree one. -/
noncomputable def conjHomotopy₁ (g : G) : (G →₀ ℤ) →ₗ[ℤ] (G × G →₀ ℤ) :=
  Finsupp.linearCombination ℤ fun x => single (g, g⁻¹ * x * g) (1 : ℤ) - single (x, g) 1

/-- The homotopy relation on a generator. -/
theorem conjHomotopy_single (g a b : G) :
    d₃₂ (Rep.trivial ℤ G ℤ) (conjHomotopy₂ g (single (a, b) 1)) +
        conjHomotopy₁ g (single b 1 - single (a * b) 1 + single a 1) =
      (single (g⁻¹ * a * g, g⁻¹ * b * g) (1 : ℤ) : G × G →₀ ℤ) - single (a, b) 1 := by
  simp only [conjHomotopy₂, conjHomotopy₁, map_add, map_sub, linearCombination_single, one_smul]
  erw [d₃₂_trivial_single, d₃₂_trivial_single, d₃₂_trivial_single]
  have e1 : g * (g⁻¹ * a * g) = a * g := by group
  have e2 : g * (g⁻¹ * b * g) = b * g := by group
  have e3 : g⁻¹ * a * g * (g⁻¹ * b * g) = g⁻¹ * (a * b) * g := by group
  simp only [e1, e2, e3]
  abel

/-- Conjugation fixes the class of every two-cycle with trivial coefficients. -/
theorem H2π_mapCycles₂_conj (g : G) (z : cycles₂ (Rep.trivial ℤ G ℤ)) :
    H2π (Rep.trivial ℤ G ℤ)
        (mapCycles₂ (MulAut.conj g⁻¹).toMonoidHom (trivialResHom _) z) =
      H2π (Rep.trivial ℤ G ℤ) z := by
  refine (H2π_eq_iff _ _).2 ⟨conjHomotopy₂ g z.1, ?_⟩
  have key : (d₃₂ (Rep.trivial ℤ G ℤ)).hom ∘ₗ conjHomotopy₂ g +
      conjHomotopy₁ g ∘ₗ (d₂₁ (Rep.trivial ℤ G ℤ)).hom =
        (chainsMap₂ (MulAut.conj g⁻¹).toMonoidHom (trivialResHom _)).hom - LinearMap.id := by
    refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
    obtain ⟨a, b⟩ := p
    refine Eq.trans ?_ (Eq.trans (conjHomotopy_single g a b) ?_)
    · change _ + conjHomotopy₁ g (d₂₁ (Rep.trivial ℤ G ℤ) (single (a, b) 1)) = _
      erw [d₂₁_single]
      rfl
    · simp [trivialResHom]
  have hz : d₂₁ (Rep.trivial ℤ G ℤ) z.1 = 0 := z.2
  have h := LinearMap.congr_fun key z.1
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply] at h
  erw [hz, map_zero, add_zero] at h
  rw [coe_mapCycles₂]
  exact h

/-- The identity homomorphism induces the identity. -/
theorem map_trivialResHom_id (n : ℕ) :
    map (MonoidHom.id G) (trivialResHom (MonoidHom.id G)) n = 𝟙 _ := by
  rw [← map_id (A := Rep.trivial ℤ G ℤ) n]
  congr 1

/-- A composite induces the composite. -/
theorem map_trivialResHom_comp {H K : Type} [Group H] [Group K] (f : G →* H) (g : H →* K)
    (n : ℕ) :
    map (g.comp f) (trivialResHom (g.comp f)) n =
      map f (trivialResHom f) n ≫ map g (trivialResHom g) n := by
  rw [← map_comp f g (trivialResHom f) (trivialResHom g) n]
  congr 1

/-- An endomorphism fixes the classes of all two-cycles exactly when it induces the identity on
second homology. -/
theorem mapCycles₂_comp_H2π_eq_iff (f : G →* G) :
    mapCycles₂ f (trivialResHom f) ≫ H2π (Rep.trivial ℤ G ℤ) = H2π (Rep.trivial ℤ G ℤ) ↔
      map f (trivialResHom f) 2 = 𝟙 (groupHomology (Rep.trivial ℤ G ℤ) 2) := by
  rw [← cancel_epi (H2π (Rep.trivial ℤ G ℤ)), H2π_comp_map, Category.comp_id]

/-- Inner automorphisms induce the identity on second homology. -/
theorem map_conj_eq_id (g : G) :
    map (MulEquiv.toMonoidHom (MulAut.conj g : G ≃* G)) (trivialResHom _) 2 =
      𝟙 (groupHomology (Rep.trivial ℤ G ℤ) 2) := by
  rw [show g = g⁻¹⁻¹ from (inv_inv g).symm, ← cancel_epi (H2π (Rep.trivial ℤ G ℤ)), H2π_comp_map,
    Category.comp_id]
  ext z
  exact H2π_mapCycles₂_conj g⁻¹ z

end groupHomology
