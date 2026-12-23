import Canon.Lemmas.FurtherProofs.EmergentFermions.PointParticles.Equivariantization

/-!
# Objects with an action in equivalent categories

Let a group act on a monoidal functor such that the source is the category of objects of the target
with an action. The same holds for the composite with a monoidal equivalence of the target, and for
the composite with a full and essentially surjective monoidal functor to the source.

## Main results

* `FurtherProofs.EmergentFermions.Equivariantization.nonempty_comp`
* `FurtherProofs.EmergentFermions.Equivariantization.precomp`
-/

universe w v v' v'' u u' u''

open CategoryTheory Functor.LaxMonoidal

namespace FurtherProofs.EmergentFermions.Equivariantization

variable {E : Type u} [Category.{v} E] [MonoidalCategory E] {C : Type u'} [Category.{v'} C]
  [MonoidalCategory C] {W : E ⥤ C} [W.Monoidal] {G : Type w} [Group G] {g₀ : G}
  {p : ∀ V : C, V ⟶ V} (t : Equivariantization W G g₀ p)
include t

/-- The target may be replaced by an equivalent category. -/
theorem nonempty_comp {C' : Type u''} [Category.{v''} C'] [MonoidalCategory C'] (Q : C ⥤ C')
    [Q.Monoidal] [Q.IsEquivalence] {p' : ∀ V : C', V ⟶ V}
    (hp : ∀ {V V' : C'} (f : V ⟶ V'), f ≫ p' V' = p' V ≫ f)
    (h : ∀ V, Q.map (p V) = p' (Q.obj V)) :
    Nonempty (Equivariantization (W ⋙ Q) G g₀ p') := by
  refine ⟨{
    act := fun g X => Q.map (t.act g X)
    act_one := fun X => by rw [t.act_one, Q.map_id]; rfl
    act_mul := fun g h X => by rw [t.act_mul, Q.map_comp]
    act_parity := fun X => by rw [t.act_parity, h]; rfl
    naturality := fun g X Y f => by
      rw [Functor.comp_map, ← Q.map_comp, t.naturality, Q.map_comp]
    unit := fun g => by
      rw [Functor.LaxMonoidal.comp_ε, Category.assoc, ← Q.map_comp, t.unit]
    tensor := fun g X Y => by
      rw [Functor.LaxMonoidal.comp_μ, Category.assoc, ← Q.map_comp, t.tensor, Q.map_comp,
        ← Category.assoc, ← Category.assoc, μ_natural]
    exists_map := fun {X Y} φ hφ => by
      obtain ⟨f, hf⟩ := t.exists_map (Q.preimage φ) fun g => Q.map_injective (by
        rw [Q.map_comp, Q.map_comp, Q.map_preimage]
        exact hφ g)
      exact ⟨f, by rw [Functor.comp_map, hf, Q.map_preimage]⟩
    exists_obj := fun V ρ h₁ h₂ h₀ => by
      let j := Q.objObjPreimageIso V
      obtain ⟨X, i, hi⟩ := t.exists_obj (Q.objPreimage V)
        (fun g => Q.preimage (j.hom ≫ ρ g ≫ j.inv)) (Q.map_injective (by
          rw [Q.map_preimage, h₁, Category.id_comp, j.hom_inv_id, Q.map_id]))
        (fun g h => Q.map_injective (by
          simp only [Q.map_preimage, Q.map_comp, h₂, Category.assoc, Iso.inv_hom_id_assoc]))
        (Q.map_injective (by
          rw [Q.map_preimage, h₀, h, ← Category.assoc, hp, Category.assoc, j.hom_inv_id,
            Category.comp_id]))
      refine ⟨X, Q.mapIso i ≪≫ j, fun g => ?_⟩
      have := congrArg (Q.map · ≫ j.hom) (hi g)
      simpa using this }⟩

/-- The source may be replaced by a category with a full and essentially surjective functor to
it. -/
def precomp {E' : Type u''} [Category.{v''} E'] [MonoidalCategory E'] (Q : E' ⥤ E) [Q.Monoidal]
    [Q.Full] [Q.EssSurj] : Equivariantization (Q ⋙ W) G g₀ p where
  act g X := t.act g (Q.obj X)
  act_one X := t.act_one _
  act_mul g h X := t.act_mul g h _
  act_parity X := t.act_parity _
  naturality g _ _ f := t.naturality g (Q.map f)
  unit g := by
    rw [Functor.LaxMonoidal.comp_ε, Category.assoc, t.naturality, ← Category.assoc, t.unit]
  tensor g X Y := by
    rw [Functor.LaxMonoidal.comp_μ, Category.assoc, t.naturality, ← Category.assoc, t.tensor,
      Category.assoc]
  exists_map φ hφ := by
    obtain ⟨f, hf⟩ := t.exists_map φ hφ
    exact ⟨Q.preimage f, by rw [Functor.comp_map, Q.map_preimage, hf]⟩
  exists_obj V ρ h₁ h₂ h₀ := by
    obtain ⟨X, i, hi⟩ := t.exists_obj V ρ h₁ h₂ h₀
    let j := Q.objObjPreimageIso X
    refine ⟨Q.objPreimage X, W.mapIso j ≪≫ i, fun g => ?_⟩
    have := t.naturality g j.hom
    rw [Iso.trans_hom, Functor.mapIso_hom, ← Category.assoc, ← this, Category.assoc, hi,
      Category.assoc]

end FurtherProofs.EmergentFermions.Equivariantization
