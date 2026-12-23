/-
The fibres of the bundle of the infinitesimal automorphisms that a torus moves.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.AssemblyNodes
import Canon.Lemmas.GromovWitten.FixedMaps.DefBundle
import Canon.Lemmas.GromovWitten.FixedMaps.FreeEnds
import Canon.Lemmas.GromovWitten.FixedMaps.Vertices

/-!
# The moving infinitesimal automorphisms of an assembled map

A torus acts on the domain of an assembled map, and so on the infinitesimal automorphisms of the
domain.  Those that it moves are given by their values at the free ends of covers, so they form the
fibre of `autBundle`.

## Main definition

* `GromovWitten.FixedMaps.IsAssembly.autEquiv`: the moving infinitesimal automorphisms as a fibre.

## Main results

* `GromovWitten.FixedMaps.IsAssembly.cover_notMem_specialSet_iff`: the free ends.
* `GromovWitten.FixedMaps.IsAssembly.autEquiv_fieldAction`: the action of the torus.
* `GromovWitten.FixedMaps.IsAssembly.autEquiv_map`: isomorphisms of maps.
-/

open Function Set RiemannSurface GromovWitten.TorusKnotBrane
open StableMappingClass.Moduli (IsNodalIso)
open StableMappingClass.Recon (curveDeriv)
open scoped Manifold OnePoint

noncomputable section

namespace GromovWitten.FixedMaps

variable {g d h n a b e : ℕ} {Γ : FixedGraph g d h a b e} {m : Fin n → Fin a ⊕ Fin b}
  {C : ∀ v, StableNodalCurve (Γ.genus v) (numPoints Γ m v)} {f : StableMap g (h + n) d}
  {i : ∀ v, (C v).carrier → f.curve.carrier} {j : Fin e → OnePoint ℂ → f.curve.carrier}
  {t : ℂ} {ζ : atlas ℂ f.curve.carrier → ℂ → ℂ}

namespace IsAssembly

/-- **The free ends of covers**: an end of a cover is a node or a marked point, or it is alone at
its vertex, which is a point. -/
theorem cover_notMem_specialSet_iff (hA : IsAssembly Γ m C f i j) {s : Fin e × Bool} :
    j s.1 (endPoint s.2) ∉ f.curve.specialSet ↔ IsPoint Γ m (slotVertex Γ m (.inl s)) ∧
      (slots Γ m (slotVertex Γ m (.inl s))).length = 1 := by
  have hend {s t : Fin e × Bool} (h : j s.1 (endPoint s.2) = j t.1 (endPoint t.2)) : s = t :=
    Prod.ext (hA.cover_injective h).1 (endPoint_injective (hA.cover_injective h).2)
  have hb : j s.1 (endPoint s.2) ∈ f.curve.branchSet ↔ ¬ IsPoint Γ m (slotVertex Γ m (.inl s)) ∨
      ∃ t, s ≠ t ∧ slotVertex Γ m (.inl s) = slotVertex Γ m (.inl t) := by
    rw [← hA.mem_branches_cover]
    constructor
    · rintro ⟨⟨k, _ | _⟩, hk⟩
      exacts [.inl ⟨k, hk⟩, .inr ⟨k, hk⟩]
    · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
      exacts [⟨(k, false), hk⟩, ⟨(k, true), hk⟩]
  have hs : Sum.inl s ∈ slots Γ m (slotVertex Γ m (.inl s)) := mem_slots.2 rfl
  constructor
  · intro h
    obtain ⟨hp, hne⟩ := not_or.1 (hb.not.1 fun h' => h (.inl h'))
    rw [not_not] at hp
    refine ⟨hp, ((List.perm_ext_iff_of_nodup nodup_slots (List.nodup_singleton (.inl s))).2
      fun x => ⟨fun hx => List.mem_singleton.2 ?_, fun hx => ?_⟩).length_eq⟩
    · rcases x with t | y
      · by_contra hst
        exact hne ⟨t, fun h' => hst (h' ▸ rfl), (mem_slots.1 hx).symm⟩
      · exact absurd (.inr ⟨y, hA.mark_cover y s (mem_slots.1 hx) hp⟩) h
    · rwa [List.mem_singleton.1 hx]
  · rintro ⟨hp, hl⟩
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 hl
    have hx' {y : Fin e × Bool ⊕ Fin (h + n)}
        (hy : slotVertex Γ m y = slotVertex Γ m (.inl s)) : y = .inl s := by
      rw [← mem_slots, hx, List.mem_singleton] at hy
      rw [hx, List.mem_singleton] at hs
      rw [hy, hs]
    rintro (h | ⟨y, hy⟩)
    · obtain ⟨t, ht, hst⟩ := (hb.1 h).resolve_left (not_not.2 hp)
      exact ht (Sum.inl_injective (hx' hst.symm)).symm
    · by_cases hv : IsPoint Γ m (slotVertex Γ m (.inr y))
      · obtain ⟨t, ht⟩ := hA.exists_slotVertex_eq hv
        rw [hend (hy.symm.trans (hA.mark_cover y t ht.symm (ht ▸ hv)))] at hx'
        exact Sum.inr_ne_inl (hx' ht.symm)
      · obtain ⟨k, hk, hky⟩ := exists_getElem?_slots (Γ := Γ) (m := m) (.inr y)
        rw [hA.length_slots _ hv] at hk
        exact hA.curve_ne_cover hv _ _ _ ((hA.mark_curve _ ⟨k, hk⟩ y hv hky).symm.trans hy)

/-- **The infinitesimal automorphisms of the domain that the torus moves**, as the fibre of
`autBundle`: such a vector field is given by its values at the free ends of the covers, in the
coordinates of these. -/
def autEquiv (hA : IsAssembly Γ m C f i j) (ht : t ≠ 0)
    (hζ : IsRotation f.curve.specialSet j (fun k => t / (Γ.degree k : ℕ)) ζ) :
    LinearMap.range (fieldAction ⟨ζ, hζ.mem⟩) ≃ₗ[ℂ] (autBundle Γ m t).fibre C :=
  hζ.movingEquiv (fun k => div_ne_zero ht (Nat.cast_ne_zero.2 (Γ.degree_pos k).ne')) ≪≫ₗ
    .funCongrLeft ℂ ℂ
      { toFun := fun x : (autBundle Γ m t).index × Unit =>
          ⟨x.1.1.1, hA.cover_notMem_specialSet_iff.2 x.1.1.2⟩
        invFun := fun s => (⟨⟨s.1, hA.cover_notMem_specialSet_iff.1 s.2⟩, ()⟩, ())
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl } ≪≫ₗ
    .curry ℂ ℂ (autBundle Γ m t).index Unit

/-- The torus acts on the moving infinitesimal automorphisms as on the fibre. -/
theorem autEquiv_fieldAction (hA : IsAssembly Γ m C f i j) (ht : t ≠ 0)
    (hζ : IsRotation f.curve.specialSet j (fun k => t / (Γ.degree k : ℕ)) ζ)
    (v : LinearMap.range (fieldAction ⟨ζ, hζ.mem⟩)) :
    hA.autEquiv ht hζ ⟨fieldAction ⟨ζ, hζ.mem⟩ v, LinearMap.mem_range_self _ _⟩ =
      (autBundle Γ m t).torusAction C (hA.autEquiv ht hζ v) := by
  funext x k
  refine (hζ.endValue_fieldAction x.1.1 v.1).trans (congrArg (· * _) ?_)
  change _ = endWeight Γ t x.1.1
  rw [endWeight]
  split_ifs
  exacts [(neg_div _ _).symm, rfl]

/-- **Isomorphisms of assembled maps** act on the moving infinitesimal automorphisms as on the
fibres of `autBundle`. -/
theorem autEquiv_map {C' : ∀ v, StableNodalCurve (Γ.genus v) (numPoints Γ m v)}
    {f' : StableMap g (h + n) d} {i' : ∀ v, (C' v).carrier → f'.curve.carrier}
    {j' : Fin e → OnePoint ℂ → f'.curve.carrier} {ζ' : atlas ℂ f'.curve.carrier → ℂ → ℂ}
    (hA : IsAssembly Γ m C f i j) (hA' : IsAssembly Γ m C' f' i' j') (ht : t ≠ 0)
    (hζ : IsRotation f.curve.specialSet j (fun k => t / (Γ.degree k : ℕ)) ζ)
    (hζ' : IsRotation f'.curve.specialSet j' (fun k => t / (Γ.degree k : ℕ)) ζ')
    {H : RiemannSurface.Biholomorph f.curve.carrier f'.curve.carrier}
    (hH : ∀ k z, H.toEquiv (j k z) = j' k z)
    {φ : ∀ v, RiemannSurface.Biholomorph (C v).carrier (C' v).carrier}
    (hφ : ∀ v, IsNodalIso (C v) (C' v) (φ v))
    {v : LinearMap.range (fieldAction ⟨ζ, hζ.mem⟩)}
    {v' : LinearMap.range (fieldAction ⟨ζ', hζ'.mem⟩)}
    (hv : ∀ x, fieldValue (H.toEquiv x) v'.1.1 = curveDeriv H.toEquiv x (fieldValue x v.1.1)) :
    hA'.autEquiv ht hζ' v' = (autBundle Γ m t).map φ hφ (hA.autEquiv ht hζ v) :=
  funext₂ fun x _ => hζ.endValue_map hζ' H.mdifferentiable_toFun hH hv x.1.1

end IsAssembly

end GromovWitten.FixedMaps
