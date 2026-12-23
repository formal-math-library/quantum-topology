import Canon.Lemmas.InfinityCat.Limits.FibreLimits

/-!
# Limit cones in fibres over all diagrams

When the fibres of a map have limits of a shape, every diagram in a fibre has a cone that is a
limit cone in that fibre (Lurie, *Higher topos theory*, Proposition 4.3.1.10, dualised).

## Main results

* `InfinityCat.relativeLimitCones.exists_cone_over`: for one diagram, with any property.
* `InfinityCat.relativeLimitCones.exists_isLimitInFibre`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SSet

namespace InfinityCat.relativeLimitCones

variable {S X L : SSet.{u}} {q : X ⟶ S}

/-- If the diagram of a vertex has, seen in a fibre, a cone with some property, the vertex is
under a vertex of cones all of whose readings in a fibre have the property. -/
theorem exists_cone_over (R : ∀ s : S _⦋0⦌, (L ⊗ Δ[1] ⟶ (fibre q s : SSet.{u})) →
      (fibre q s : SSet.{u}) _⦋0⦌ → Prop) (w : (relativeDiagrams q L) _⦋0⦌)
    (hlim : ∀ s (d : L ⟶ (fibre q s : SSet.{u})),
      d ≫ (fibre q s).ι = lift (𝟙 L) (const (stdSimplex.obj₀Equiv.symm 0)) ≫
        relativeDiagrams.diagram (SSet.yonedaEquiv.symm w) →
      ∃ (h : L ⊗ Δ[1] ⟶ (fibre q s : SSet.{u})) (x : (fibre q s : SSet.{u}) _⦋0⦌),
        ι₁ ≫ h = d ∧ ι₀ ≫ h = const x ∧ R s h x) :
    ∃ z, (toDiagrams q L).app _ z = w ∧
      ∀ (s : S _⦋0⦌) (h : L ⊗ Δ[1] ⟶ (fibre q s : SSet.{u})) (x : (fibre q s : SSet.{u}) _⦋0⦌),
        h ≫ (fibre q s).ι = coneAt z → x.1 = apexAt z → R s h x := by
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let W : (Δ[0] : SSet.{u}) ⟶ relativeDiagrams q L := SSet.yonedaEquiv.symm w
  let s : S _⦋0⦌ := SSet.yonedaEquiv (relativeDiagrams.base W)
  have hW : relativeDiagrams.base W = const s :=
    SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const s).symm
  have hd : (lift (𝟙 L) (const pt) ≫ relativeDiagrams.diagram W) ≫ q = const s := by
    rw [Category.assoc, relativeDiagrams.diagram_comp, lift_snd_assoc, hW, comp_const]
  obtain ⟨h, x, h₁, hx, hh⟩ := hlim s (Subcomplex.lift _ (range_le_fibre _ _ _ hd))
    (Subcomplex.lift_ι _ _)
  obtain ⟨c, hcone, hapex⟩ := exists_hom (p := q) (L := L) (T := Δ[0])
    (fst L Δ[0] ▷ Δ[1] ≫ h ≫ (fibre q s).ι) (const x.1)
    (by
      rw [ι₀_comp_assoc, ← Category.assoc ι₀, hx, const_comp, comp_const, comp_const]
      rfl)
    (by
      simp only [Category.assoc, fibre_ι_comp, comp_const, const_comp]
      rw [(vertex_mem_fibre_iff q s x.1).1 x.2])
  have hcd : c ≫ toDiagrams q L = W := by
    refine relativeDiagrams.hom_ext ?_ ?_
    · rw [diagram_comp_toDiagrams, hcone, ι₁_comp_assoc, ← Category.assoc ι₁, h₁,
        Subcomplex.lift_ι, ← Category.assoc, comp_lift, comp_const, Category.comp_id]
      ext m ⟨l, t⟩
      exact congrArg (fun z => (relativeDiagrams.diagram W).app m (l, z))
        (stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _)
    · rw [base_comp_toDiagrams, hapex, hW, const_comp,
        (vertex_mem_fibre_iff q s x.1).1 x.2]
  have hz : coneAt (c.app _ pt) = h ≫ (fibre q s).ι := by
    rw [coneAt_app, hcone, ← comp_whiskerRight_assoc, lift_fst]
    ext m ⟨l, t⟩
    rfl
  have hza : apexAt (c.app _ pt) = x.1 :=
    (congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ X => φ.app _ pt) hapex).trans (const_app_vertex _ _)
  refine ⟨c.app _ pt, ?_, fun s' h' x' hh' hx' => ?_⟩
  · refine (congrArg (fun φ : (Δ[0] : SSet.{u}) ⟶ relativeDiagrams q L => φ.app _ pt) hcd).trans ?_
    refine (congrArg (W.app _)
      (stdSimplex.ext pt _ fun _ => Subsingleton.elim (α := Fin 1) _ _)).trans
      (Equiv.apply_symm_apply SSet.yonedaEquiv w)
  · obtain rfl : s = s' := by
      rw [← (vertex_mem_fibre_iff q s x.1).1 x.2, ← hza, ← hx']
      exact (vertex_mem_fibre_iff q s' x'.1).1 x'.2
    obtain rfl : h' = h := (cancel_mono (fibre q s).ι).1 (hh'.trans hz)
    obtain rfl : x' = x := Subtype.ext (hx'.trans hza)
    exact hh

/-- Diagrams in a fibre with limits are under cones which are limit cones in the fibre. -/
theorem exists_isLimitInFibre
    (hlim : ∀ s (d : L ⟶ (fibre q s : SSet.{u})), ∃ (h : L ⊗ Δ[1] ⟶ (fibre q s : SSet.{u}))
      (x : (fibre q s : SSet.{u}) _⦋0⦌), ι₁ ≫ h = d ∧ ι₀ ≫ h = const x ∧ IsFinalCone h x)
    (w : (relativeDiagrams q L) _⦋0⦌) :
    ∃ z, (toDiagrams q L).app _ z = w ∧ IsLimitInFibre z :=
  exists_cone_over (fun _ h x => IsFinalCone h x) w fun s d _ => hlim s d

end InfinityCat.relativeLimitCones
