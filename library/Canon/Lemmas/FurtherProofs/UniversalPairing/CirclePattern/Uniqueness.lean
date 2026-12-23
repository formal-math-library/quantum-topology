/-
Automorphisms of the group of a circle pattern that keep the components of its surface.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.SquareSummable.Packing

/-!
# Automorphisms over the components of a circle pattern

Let a group act on the discs of a circle pattern, and let every automorphism of the reflection group
of the discs, extended by the acting group, be induced by an isometry.  An automorphism of the
acting group that is inner on the subgroups of all components of the surface permutes the discs.  If
it is the identity on the subgroup of one component, the isometry commutes with the reflections in
the planes there, so it is the identity, and so is the automorphism.

## Main results

* `UniversalPairing.CirclePattern.eq_one_of_commute`: an isometry that commutes with the reflections
  near a triangle.
* `UniversalPairing.IsComponentSystem.exists_equiv`: the permutation of the discs.
* `UniversalPairing.IsReflectionRep.apply_eq_and_eq_one`: automorphisms over the components.
-/

open CoxeterExtension Function Hyperbolic Hyperbolic.UpperHalfSpace

noncomputable section

namespace UniversalPairing

section Isometry

variable {u v : Wall} {T : UpperHalfSpace ≃ᵢ UpperHalfSpace}

/-- An isometry that commutes with the reflection in a plane keeps its function up to the sign. -/
theorem value_apply_or (h : Commute T u.refl) :
    (∀ p, u.value (T p) = u.value p) ∨ ∀ p, u.value (T p) = -u.value p := by
  obtain ⟨v, hv⟩ := Wall.exists_value_apply_eq T u
  rcases Wall.eq_or_eq_neg_of_refl_eq (u := u) (v := v)
    (by rw [← Wall.conj_refl hv, h.eq, mul_inv_cancel_right]) with rfl | rfl
  · exact Or.inl hv
  · exact Or.inr fun p => by rw [← hv p, Wall.value_neg, neg_neg]

/-- An isometry that commutes with the reflections in two disjoint planes keeps their functions. -/
theorem value_apply_eq (hu : Commute T u.refl) (hv : Commute T v.refl) (huv : u.inner v ≤ -1)
    {o : UpperHalfSpace} (ho : 0 < u.value o + v.value o) (p : UpperHalfSpace) :
    u.value (T p) = u.value p := by
  refine (value_apply_or hu).resolve_right (fun h => ?_) p
  obtain ⟨q, hq, -⟩ := v.exists_value_eq_zero o
  have h1 := Wall.value_add_pos q huv ho
  have h2 := Wall.value_add_pos (T q) huv ho
  have h3 : v.value (T q) = 0 := by
    rcases value_apply_or hv with h | h <;> simp [h, hq]
  rw [hq] at h1
  rw [h, h3] at h2
  linarith

end Isometry

variable {X : Type} [Group X] {F : Type} [MulAction X F] {D : SimpleGraph F} {κ : F → Bool}

/-- **An isometry that commutes with the reflections in the planes of a triangle, its vertices and
the neighbouring triangles is the identity.** -/
theorem CirclePattern.eq_one_of_commute (C : CirclePattern X D) (hT : IsTriangulation X D κ) {v : F}
    (hv : κ v = true) {T : UpperHalfSpace ≃ᵢ UpperHalfSpace}
    (h : ∀ a, D.Adj v a → Commute T (C.wall a).refl ∧
      ∀ w, D.Adj w a → Commute T (C.wall w).refl) : T = 1 := by
  obtain ⟨a, b, c, hab, hac, hbc, hadj⟩ := exists_neighbours hT hv
  have ha := (hadj a).2 (by simp)
  have hb := (hadj b).2 (by simp)
  have hc := (hadj c).2 (by simp)
  have hplain : ∀ {x y}, D.Adj v x → D.Adj v y → x ≠ y → ∀ p,
      (C.wall x).value (T p) = (C.wall x).value p := fun {x y} hx hy hxy =>
    value_apply_eq (h x hx).1 (h y hy).1 (C.inner_eq hT hv hx hy hxy).le (C.add_pos x y)
  have hshaded : ∀ p, (C.wall v).value (T p) = (C.wall v).value p := by
    obtain ⟨w, ⟨hwv, hwa, -⟩, -⟩ := hT.existsUnique_opposite hv ha hb hab
    exact value_apply_eq ((h a ha).2 v ha) ((h a ha).2 w hwa)
      (C.inner_le_of_colour hT hwv.symm (colour_eq hT ha.symm hwa.symm)) (C.add_pos v w)
  have hli := ((Pi.basisFun ℝ (Fin 4)).is_basis_iff_det.2 (isUnit_iff_ne_zero.2
    (spanDet_ne_zero (C.inner_eq hT hv ha hb hab) (C.inner_eq hT hv hb hc hbc)
      (C.inner_eq hT hv hc ha hac.symm) (C.inner_eq_zero ha) (C.inner_eq_zero hb)
      (C.inner_eq_zero hc)))).1
  refine IsometryEquiv.ext fun p => toHyperboloid_injective (sub_eq_zero.1
    (eq_zero_of_lorentz_eq_zero hli fun i => ?_))
  have key : ∀ u : Wall, u.value (T p) = u.value p →
      lorentz (toHyperboloid (T p) - toHyperboloid p) u.normalVector = 0 := fun u hu => by
    rw [Wall.value_eq_lorentz, Wall.value_eq_lorentz] at hu
    rw [lorentz_apply, lorentz_apply] at hu
    rw [map_sub, LinearMap.sub_apply, lorentz_apply, lorentz_apply]
    linarith
  fin_cases i
  · exact key _ (hshaded p)
  · exact key _ (hplain ha hb hab p)
  · exact key _ (hplain hb ha hab.symm p)
  · exact key _ (hplain hc ha hac.symm p)

namespace IsComponentSystem

variable {I : Type} {S : I → Set F} {L : I → Subgroup X}

variable (D S) in
/-- The vertices of a component and its triangles. -/
def part (i : I) : Set F := {u | u ∈ S i ∨ ∃ a ∈ S i, D.Adj u a}

variable (hS : IsComponentSystem D κ S L) (hT : IsTriangulation X D κ)
include hS hT

/-- A triangle or vertex of a component moves with a vertex of the component. -/
theorem exists_mem_of_mem_part {i : I} {u : F} (hu : u ∈ part D S i) :
    ∃ a ∈ S i, ∀ (j : I) (g : X), g • u ∈ part D S j ↔ g • a ∈ S j := by
  rcases hu with hu | ⟨a, ha, hua⟩
  · refine ⟨u, hu, fun j g => ⟨fun h => h.resolve_right fun ⟨b, hb, hub⟩ => ?_, Or.inl⟩⟩
    refine hT.colour_ne _ _ hub ?_
    rw [hT.colour_smul, hS.plain hu, hS.plain hb]
  · have hadj (g : X) : D.Adj (g • u) (g • a) := hT.invariant g hua
    have hκ : κ u = true := Bool.eq_true_of_not_eq_false fun h =>
      hT.colour_ne _ _ hua (h.trans (hS.plain ha).symm)
    refine ⟨a, ha, fun j g => ⟨?_, fun h => Or.inr ⟨_, h, hadj g⟩⟩⟩
    rintro (h | ⟨b, hb, hub⟩)
    · rw [← hT.colour_smul g, hS.plain h] at hκ
      exact absurd hκ Bool.false_ne_true
    · exact hS.mem_of_adj ((hT.colour_smul g u).trans hκ) hub (hadj g) hb

/-- The translates of the components with their triangles cover, and neighbours lie in one. -/
theorem exists_smul_mem_part {u v : F} (h : D.Adj u v) :
    ∃ (i : I) (g : X), g • u ∈ part D S i ∧ g • v ∈ part D S i := by
  wlog hv : κ v = false generalizing u v
  · obtain ⟨i, g, hi⟩ := this h.symm (Bool.eq_false_of_not_eq_true fun hu =>
      hT.colour_ne _ _ h (hu.trans (Bool.eq_true_of_not_eq_false hv).symm))
    exact ⟨i, g, hi.symm⟩
  obtain ⟨i, g, hi⟩ := hS.exists_smul_mem hv
  exact ⟨i, g, Or.inr ⟨_, hi, hT.invariant g h⟩, Or.inl hi⟩

/-- Every triangle or vertex has a translate in one of the components. -/
theorem exists_smul_mem_part_self (u : F) : ∃ (i : I) (g : X), g • u ∈ part D S i := by
  rcases hu : κ u with _ | _
  · obtain ⟨i, g, hi⟩ := hS.exists_smul_mem hu
    exact ⟨i, g, Or.inl hi⟩
  · obtain ⟨a, b, c, -, -, -, h⟩ := CirclePattern.exists_neighbours hT hu
    obtain ⟨i, g, hi, -⟩ := hS.exists_smul_mem_part hT ((h a).2 (Or.inl rfl))
    exact ⟨i, g, hi⟩

variable {φ : X ≃* X} {r : I → X}

/-- **An automorphism that is inner on the subgroups of the components moves the discs.** -/
theorem exists_shift (hφ : ∀ i, ∀ l ∈ L i, φ l = r i * l * (r i)⁻¹) :
    ∃ f : F → F, ∀ i g u, g • u ∈ part D S i → f u = φ g⁻¹ • r i • g • u := by
  choose i g hg using hS.exists_smul_mem_part_self hT
  refine ⟨fun u => φ (g u)⁻¹ • r (i u) • g u • u, fun j h u hu => ?_⟩
  obtain ⟨a, ha, hau⟩ := hS.exists_mem_of_mem_part hT (hg u)
  have hu' := (hau j (h * (g u)⁻¹)).1 (by rwa [mul_smul, inv_smul_smul])
  obtain rfl : i u = j := hS.eq_of_mem ha hu'
  have hl := hφ _ _ ((hS.smul_mem_iff _ ha).1 hu')
  rw [map_mul, map_inv, mul_inv_eq_iff_eq_mul] at hl
  simp only [smul_smul, map_inv, hl]
  congr 1
  group

/-- The inverse automorphism moves the discs back. -/
theorem shift_shift {f f' : F → F}
    (hf : ∀ i g u, g • u ∈ part D S i → f u = φ g⁻¹ • r i • g • u)
    (hf' : ∀ i g u, g • u ∈ part D S i → f' u = φ.symm g⁻¹ • (φ.symm (r i))⁻¹ • g • u) (u : F) :
    f' (f u) = u := by
  obtain ⟨i, g, hg⟩ := hS.exists_smul_mem_part_self hT u
  have h : ((r i)⁻¹ * φ g) • f u = g • u := by
    rw [hf i g u hg, smul_smul, smul_smul, smul_smul, map_inv]
    congr 1
    group
  rw [hf' i ((r i)⁻¹ * φ g) _ (by rwa [h]), h, mul_inv_rev, inv_inv, map_mul, ← map_inv φ,
    φ.symm_apply_apply, smul_smul, smul_smul]
  simp

/-- **The permutation of the discs** given by an automorphism that is inner on the subgroups of the
components. -/
theorem exists_equiv (hφ : ∀ i, ∀ l ∈ L i, φ l = r i * l * (r i)⁻¹) :
    ∃ σ : F ≃ F, (∀ g u, σ (g • u) = φ g • σ u) ∧ (∀ u v, D.Adj (σ u) (σ v) ↔ D.Adj u v) ∧
      ∀ i, ∀ u ∈ part D S i, σ u = r i • u := by
  obtain ⟨f, hf⟩ := hS.exists_shift hT hφ
  have hφ' : ∀ i, ∀ l ∈ L i,
      φ.symm l = (φ.symm (r i))⁻¹ * l * (φ.symm (r i))⁻¹⁻¹ := fun i l hl => by
    refine φ.injective ?_
    rw [φ.apply_symm_apply, map_mul, map_mul, map_inv, map_inv, map_inv, φ.apply_symm_apply,
      hφ i l hl]
    group
  obtain ⟨f', hf'⟩ := hS.exists_shift hT hφ'
  have key : ∀ {φ : X ≃* X} {r : I → X} {f : F → F},
      (∀ i g u, g • u ∈ part D S i → f u = φ g⁻¹ • r i • g • u) →
        ∀ u v, D.Adj u v → D.Adj (f u) (f v) := fun {φ r f} hf u v huv => by
    obtain ⟨i, g, hu, hv⟩ := hS.exists_smul_mem_part hT huv
    rw [hf i g u hu, hf i g v hv]
    exact hT.invariant _ (hT.invariant _ (hT.invariant _ huv))
  have hff' := hS.shift_shift hT hf hf'
  have hf'f := hS.shift_shift hT (φ := φ.symm) (f' := f) hf' fun i g u h => by
    rw [hf i g u h, φ.symm_symm, map_inv φ (φ.symm _), φ.apply_symm_apply, inv_inv]
  refine ⟨⟨f, f', hff', hf'f⟩, fun g u => ?_, fun u v => ⟨fun h => ?_, key hf u v⟩,
    fun i u hu => ?_⟩
  · obtain ⟨i, h, hu⟩ := hS.exists_smul_mem_part_self hT u
    change f (g • u) = φ g • f u
    rw [hf i h u hu, hf i (h * g⁻¹) (g • u) (by rwa [mul_smul, inv_smul_smul]), mul_smul,
      inv_smul_smul, mul_inv_rev, inv_inv, map_mul, mul_smul]
  · have h' : D.Adj (f' (f u)) (f' (f v)) := key hf' _ _ h
    rwa [hff', hff'] at h'
  · change f u = _
    rw [hf i 1 u (by rwa [one_smul]), inv_one, map_one, one_smul, one_smul]

end IsComponentSystem

/-- **Automorphisms over the components are trivial.**  Let all automorphisms of the reflection
group of a circle pattern, extended by the group that acts, be induced by isometries.  If an
automorphism of the acting group is on the subgroup of each component the conjugation by some
element, and this element is the identity for one component, then it is so for all components, and
the automorphism is the identity. -/
theorem IsReflectionRep.apply_eq_and_eq_one {hD : IsInvariant X D}
    {ρ : Ext hD →* (UpperHalfSpace ≃ᵢ UpperHalfSpace)} (h : IsReflectionRep ρ)
    (hrigid : ∀ α : Ext hD ≃* Ext hD, ∃ T : UpperHalfSpace ≃ᵢ UpperHalfSpace,
      ∀ z, ρ (α z) = T * ρ z * T⁻¹) (ho : ∀ g, ρ (incl hD g) ∈ orientationPreserving)
    (hT : IsTriangulation X D κ) {I : Type} {S : I → Set F} {L : I → Subgroup X}
    (hS : IsComponentSystem D κ S L) {φ : X ≃* X} {r : I → X}
    (hφ : ∀ i, ∀ l ∈ L i, φ l = r i * l * (r i)⁻¹) {i : I} (hi : r i = 1) :
    (∀ g, φ g = g) ∧ ∀ k, r k = 1 := by
  obtain ⟨wall, o, hw, hs, h0, h1, hp⟩ := h.exists_walls hrigid
  let C : CirclePattern X D :=
    { φ := ρ.comp (incl hD)
      orientation := ho
      wall := wall
      value_smul := hs
      inner_eq_zero := h0 _ _
      inner_le := h1 _ _
      base := o
      value_base_pos := hp }
  obtain ⟨σ, hσ, hadj, hpart⟩ := hS.exists_equiv hT hφ
  have hσ' : ∀ g u, σ.symm (g • u) = φ.symm g • σ.symm u := fun g u => σ.injective (by
    rw [σ.apply_symm_apply, hσ, φ.apply_symm_apply, σ.apply_symm_apply])
  let α : Ext hD ≃* Ext hD := MonoidHom.toMulEquiv
    (map hD hD φ.toMonoidHom σ hσ fun u v => (hadj u v).2)
    (map hD hD φ.symm.toMonoidHom σ.symm hσ' fun u v huv => (hadj _ _).1 (by simpa using huv))
    (hom_ext hD (fun u => by simp) fun g => by simp)
    (hom_ext hD (fun u => by simp) fun g => by simp)
  have hαgen : ∀ u, α (gen hD u) = gen hD (σ u) :=
    map_gen hD hD φ.toMonoidHom σ hσ fun u v => (hadj u v).2
  obtain ⟨T, hα⟩ := hrigid α
  have hgen : ∀ u ∈ IsComponentSystem.part D S i, Commute T (C.wall u).refl := fun u hu => by
    have h := hα (gen hD u)
    rw [hαgen, hpart i u hu, hi, one_smul, eq_mul_inv_iff_mul_eq, ← hw] at h
    exact h.symm
  obtain ⟨a, ha, v, hva⟩ := hS.exists_adj i
  have hv : κ v = true := Bool.eq_true_of_not_eq_false fun h =>
    hT.colour_ne _ _ hva (h.trans (hS.plain ha).symm)
  have hT1 : T = 1 := C.eq_one_of_commute hT hv fun b hvb =>
    have hb := hS.mem_of_adj hv hva hvb ha
    ⟨hgen b (Or.inl hb), fun w hwb => hgen w (Or.inr ⟨b, hb, hwb⟩)⟩
  have hα1 : ∀ z, α z = z := fun z => h.injective (by rw [hα, hT1, one_mul, inv_one, mul_one])
  refine ⟨fun g => incl_injective hD ?_, fun k => ?_⟩
  · exact (map_incl hD hD φ.toMonoidHom σ hσ (fun u v => (hadj u v).2) g).symm.trans (hα1 _)
  · obtain ⟨b, hb, -⟩ := hS.exists_adj k
    refine hT.eq_one_of_smul_eq _ b ?_
    rw [← hpart k b (Or.inl hb)]
    exact gen_injective hD ((hαgen b).symm.trans (hα1 _))

end UniversalPairing
